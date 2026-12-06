/*
   This file is part of Fjalar, a dynamic analysis framework for C/C++
   programs.

   Copyright (C) 2007-2026 University of Washington Computer Science & Engineering Department,
   Programming Languages and Software Engineering Group

   Copyright (C) 2004-2006 Philip Guo (pgbovine@alum.mit.edu),
   MIT CSAIL Program Analysis Group

   fjalar_display_debug_loc is adapted from display_debug_loc in Binutils'
   binutils/dwarf.c, which is
   Copyright (C) 2005-2022 Free Software Foundation, Inc.

   This program is free software; you can redistribute it and/or
   modify it under the terms of the GNU General Public License as
   published by the Free Software Foundation; either version 3 of the
   License, or (at your option) any later version.
*/

/* Fjalar compiles dwarf.c, its copy of Binutils' dwarf.c, by compiling this
   file, which includes it, as for readelf.c; see readelf_wrapper.c.

   dwarf.c calls Fjalar's hooks, which harvest the DWARF information that
   Fjalar needs as dwarf.c displays it.  Each hook in dwarf.c is a single
   line, which usually calls one of the functions that this file defines and
   typedata.h declares.  Fjalar code here instead of in dwarf.c cannot
   conflict with upstream changes when a newer version of Binutils is merged
   into dwarf.c.

   The other functions here give other Fjalar files access to static
   functions of dwarf.c.  */

/* Values of the pass2 and ok_to_harvest arguments of
   decode_location_expression, which dwarf.c uses.  pass2 is PASS_2 during
   the second pass over the .debug_info section, which is the one that
   harvests (see fjalar_debug_info_end), and ok_to_harvest is OK_TO_HARVEST
   if decode_location_expression is permitted to harvest.  */
#define PASS_1            0
#define PASS_2            1
#define DO_NOT_HARVEST    0
#define OK_TO_HARVEST     1

#include "dwarf.c"

/* sysdep.h disables -Wunused-function for the copy of Binutils code, but
   Fjalar's code below should get the warning.  GCC applies a diagnostic
   pragma by source location, so this one does not affect the code above.  */
#pragma GCC diagnostic warning "-Wunused-function"

/* Returns the name of DWARF tag TAG, such as "DW_TAG_variable", for
   Fjalar's debugging output.  */
const char *
dwarf_tag_name (unsigned long tag)
{
  return get_TAG_name (tag);
}

/* Returns the name of DWARF register REGNO, for Fjalar's debugging
   output.  */
const char *
dwarf_reg_name (unsigned int regno)
{
  return regname (regno, 1);
}

/* Returns NULL, which means that section SHNDX of FILE is in no CU/TU set
   of a DWARF package file.  Fjalar does not read DWARF package files, so
   dwarf.c disables upstream's version, which reads their indexes.
   readelf.c's display_debug_section calls this, but Fjalar does not call
   display_debug_section; see fjalar_display_debug_section.  */
unsigned int *
find_cu_tu_set (void *file ATTRIBUTE_UNUSED,
		unsigned int shndx ATTRIBUTE_UNUSED)
{
  return NULL;
}

/* Location expressions.  */

/* Records OP, the next operation of a location expression, in LL, unless LL
   is NULL.  LL records the first two operations, for
   frame_base_of_location_expression, the last one, and the number of
   operations.  If OK_TO_HARVEST is true and Fjalar's evaluator cannot apply
   OP, also makes the location of ENTRY, if it is a formal parameter,
   unreadable.  Examples of such an operation are one that reads an
   unreadable register, DW_OP_stack_value, and DW_OP_plus (the evaluator has
   no operand stack).  fjalar_harvest_piece handles DW_OP_piece.  */
void
fjalar_record_location_op (int ok_to_harvest, dwarf_entry *entry,
			   location_list *ll, unsigned op)
{
  if (ll)
    {
      if (ll->num_ops == 0)
	ll->first_atom = op;
      else if (ll->num_ops == 1)
	ll->second_atom = op;
      ll->atom = op;
      ll->num_ops++;
    }

  if (ok_to_harvest && location_op_kind_of (op) == LOC_OP_UNSUPPORTED)
    harvest_formal_param_location_unsupported (entry);
}

/* Harvests the operand VALUE of a DW_OP_plus_uconst operation in the
   location of ENTRY, which is either a formal parameter or a member.  */
void
fjalar_harvest_plus_uconst (dwarf_entry *entry, dwarf_vma value)
{
  harvest_formal_param_location_atom (entry, DW_OP_plus_uconst, value);
  harvest_data_member_location (entry, value);
}

/* Records OFFSET, the operand of OP, which is DW_OP_fbreg or one of
   DW_OP_breg0 through DW_OP_breg31, in LL, unless LL is NULL.  If
   OK_TO_HARVEST is true, also harvests OP and OFFSET as the location of
   ENTRY.  REGNO is the number of OP's register, or -1 for DW_OP_fbreg.  */
void
fjalar_record_offset_op (int ok_to_harvest, dwarf_entry *entry,
			 location_list *ll, unsigned op,
			 dwarf_signed_vma offset, int regno)
{
  if (ll)
    ll->atom_offset = offset;
  if (ok_to_harvest)
    {
      harvest_local_var_offset (entry, offset, regno);
      harvest_formal_param_location_atom (entry, op, offset);
    }
}

/* Harvests a DW_OP_piece operation of SIZE bytes in the location of ENTRY.
   IS_LAST_OP is true if the piece is the last operation of the location
   expression.
   Fjalar can read a location that consists of one piece, if that piece is
   the whole parameter; extractOneFormalParameterVar checks the size and
   that the piece has a location (a piece with no preceding operation is
   optimized out).  A piece that is not the last operation means that the
   parameter is split.  A piece of size 0 covers no bytes.  */
void
fjalar_harvest_piece (dwarf_entry *entry, dwarf_vma size, bool is_last_op)
{
  if (is_last_op && size != 0)
    harvest_formal_param_location_piece (entry, size);
  else
    harvest_formal_param_location_unsupported (entry);
}

/* Attributes.  */

/* ignore_die_entries is true while process_debug_info reads a DIE that
   Fjalar does not need, which is one in the subtree of an inlined
   subroutine.  While ignore_die_entries is true, ignore_die_level holds the
   level of the DIE whose subtree Fjalar skips; fjalar_end_children ends
   the skip at the null entry that terminates that subtree.  */
static int ignore_die_level;
static bool ignore_die_entries;

/* Returns true if the value of ATTRIBUTE, whose form is FORM, is a
   location list offset or index in a compilation unit whose DWARF version
   is DWARF_VERSION.  */
bool
fjalar_is_location_list_form (unsigned long attribute, unsigned long form,
		       int dwarf_version)
{
  if (form == DW_FORM_sec_offset || form == DW_FORM_loclistx)
    return true;
  // Before DWARF 4, DW_FORM_data4 and DW_FORM_data8 can be either a
  // location list offset or a constant.  A member's offset does not
  // vary with the program counter, so treat it as a constant.
  return (dwarf_version < 4
	  && (form == DW_FORM_data4 || form == DW_FORM_data8)
	  && attribute != DW_AT_data_member_location);
}

/* Returns true if read_and_display_attr_value is permitted to harvest the
   value of ATTRIBUTE of ENTRY: if PASS2 is true, ENTRY is not in a skipped
   subtree, and typedata.c records ATTRIBUTE for ENTRY.  Returns false if
   ENTRY is NULL.  */
int
fjalar_ok_to_harvest (dwarf_entry *entry, unsigned long attribute, int pass2)
{
  return !ignore_die_entries && pass2
	 && entry_is_listening_for_attribute (entry, attribute);
}

/* Harvests OFFSET, the .debug_info offset of the DIE that ATTRIBUTE of
   ENTRY refers to, if ATTRIBUTE is one that Fjalar uses.  */
void
fjalar_harvest_reference (dwarf_entry *entry, unsigned long attribute,
			  dwarf_vma offset)
{
  switch (attribute)
    {
    case DW_AT_type:
      harvest_type_value (entry, offset);
      break;
    case DW_AT_sibling:
      harvest_sibling (entry, offset);
      break;
    case DW_AT_specification:
      harvest_specification_value (entry, offset);
      break;
    case DW_AT_abstract_origin:
      harvest_abstract_origin_value (entry, offset);
      break;
    default:
      break;
    }
}

/* Harvests VALUE, the value of ATTRIBUTE of ENTRY, whose form FORM is
   DW_FORM_data4, DW_FORM_addr, or DW_FORM_sec_offset.  Since DWARF 4, a
   DW_FORM_data4 value is a constant; before, it can be an offset, such as
   of a location list, as for DW_FORM_sec_offset.  */
void
fjalar_harvest_address_or_constant (dwarf_entry *entry,
				    unsigned long attribute,
				    unsigned long form, dwarf_vma value,
				    int dwarf_version)
{
  if (form == DW_FORM_data4 && dwarf_version > 3)
    harvest_ordinary_unsigned_value (entry, attribute, value);
  else
    harvest_address_value (entry, attribute, value);
}

/* Harvests VALUE, the value of ATTRIBUTE of ENTRY, if ATTRIBUTE is
   DW_AT_stmt_list or DW_AT_decl_file, or if it is DW_AT_accessibility, VALUE
   is a known accessibility, and OK_TO_HARVEST is true.  */
void
fjalar_harvest_attribute (dwarf_entry *entry, int ok_to_harvest,
			  unsigned long attribute, dwarf_vma value)
{
  switch (attribute)
    {
    case DW_AT_accessibility:
      if (ok_to_harvest
	  && (value == DW_ACCESS_public || value == DW_ACCESS_protected
	      || value == DW_ACCESS_private))
	harvest_accessibility (entry, value);
      break;
    case DW_AT_stmt_list:
      harvest_stmt_list (entry, value);
      break;
    case DW_AT_decl_file:
      harvest_decl_file (entry, value);
      break;
    default:
      break;
    }
}

/* Harvests the location expression that LL describes as the frame base of
   ENTRY, if OK_TO_HARVEST is true and ATTRIBUTE is DW_AT_frame_base, then
   frees LL.  LL describes the value of ATTRIBUTE of ENTRY.  Other
   attributes of a function, such as DW_AT_static_link, must not overwrite
   its frame base.  */
void
fjalar_harvest_frame_base_expression (dwarf_entry *entry, int ok_to_harvest,
				      unsigned long attribute,
				      location_list *ll)
{
  if (ok_to_harvest && attribute == DW_AT_frame_base)
    harvest_frame_base_expression (entry, ll);
  VG_(free) (ll);
}

/* If OFFSET, the value of ATTRIBUTE of ENTRY, whose form is FORM, is a
   .debug_loc offset, prints "(location list)" and, if OK_TO_HARVEST is
   true, harvests OFFSET as the frame base or location of ENTRY.  Fjalar
   does not read DWARF 5 location lists, whose form is DW_FORM_loclistx.  */
void
fjalar_display_location_list_attribute (dwarf_entry *entry, int ok_to_harvest,
					unsigned long attribute,
					unsigned long form, dwarf_vma offset,
					int dwarf_version)
{
  if (form == DW_FORM_loclistx
      || !fjalar_is_location_list_form (attribute, form, dwarf_version))
    return;
  if (ok_to_harvest)
    {
      if (attribute == DW_AT_frame_base)
	harvest_frame_base (entry, DW_OP_list, offset);
      if (attribute == DW_AT_location)
	harvest_formal_param_location_list (entry, offset);
    }
  printf ("(location list)");
}

/* DIEs.  */

/* process_debug_info reads the .debug_info section twice.  The first pass,
   in which do_loc is true, counts the DIEs that Fjalar records, and then
   fjalar_debug_info_end allocates dwarf_entry_array.  The second pass
   records the DIEs in dwarf_entry_array and harvests their attributes, and
   then fjalar_debug_info_end finishes initializing dwarf_entry_array.  */

/* The number of DIEs that the second pass records.  It is 0 after the
   second pass, so that a later pass records nothing.  */
static unsigned long num_relevant_entries = 0;
/* The index in dwarf_entry_array of the next DIE that the second pass
   records.  */
static unsigned long next_entry_index;
/* The compilation unit of the DIEs that the second pass records.  */
static compile_unit *cur_comp_unit;

/* Starts the DIEs of a compilation unit, none of which is skipped yet.  */
void
fjalar_start_unit (void)
{
  ignore_die_level = -1;
  ignore_die_entries = false;
}

/* Ends the skipping of DIEs if the children of the DIE at LEVEL were being
   skipped.  process_debug_info calls this at each null DIE, which ends the
   children of the DIE at LEVEL.  */
void
fjalar_end_children (int level)
{
  if (level == ignore_die_level)
    {
      ignore_die_level = -1;
      ignore_die_entries = false;
    }
}

/* Counts the DIE at offset DIE_OFFSET, whose tag is TAG, if DO_LOC is true
   and Fjalar records the DIE.  If DO_LOC is false, records the DIE in
   dwarf_entry_array and returns its entry, or returns NULL if Fjalar does
   not record it.  LEVEL is the DIE's level in the tree of DIEs, and
   HAS_CHILDREN is true if the DIE has children.  */
dwarf_entry *
fjalar_record_die (unsigned long tag, int has_children, int level,
		   unsigned long die_offset, bool do_loc)
{
  dwarf_entry *e;

  /* tag_is_relevant_entry ignores inlined subroutines, but Fjalar must
     ignore their children, such as formal parameters, too.  Do not reset
     the level if already within an ignored subtree; the outer subtree's
     level is the one that ends the skip.  */
  if (tag == DW_TAG_inlined_subroutine && !ignore_die_entries && has_children)
    {
      ignore_die_level = level;
      ignore_die_entries = true;
    }

  if (ignore_die_entries || !tag_is_relevant_entry (tag))
    return NULL;

  if (do_loc)
    {
      num_relevant_entries++;
      return NULL;
    }

  /* If the first pass stopped early, as on corrupt DWARF, then
     fjalar_debug_info_end never allocated dwarf_entry_array, and
     dwarf_entry_array_size is 0.  If the second pass finds more DIEs than
     the first pass counted, then dwarf_entry_array has no room for them.  */
  if (num_relevant_entries == 0 || next_entry_index >= dwarf_entry_array_size)
    return NULL;

  e =&dwarf_entry_array[next_entry_index++];
  e->ID = die_offset;
  e->tag_name = tag;
  e->level = level;
  initialize_dwarf_entry_ptr (e);
  if (tag_is_compile_unit (tag))
    {
      cur_comp_unit = e->entry_ptr;
      add_comp_unit (cur_comp_unit);
    }
  e->comp_unit = cur_comp_unit;
  return e;
}

/* Ends a pass over the .debug_info section, which has NUM_UNITS
   compilation units.  After the first pass, in which DO_LOC is true,
   allocates dwarf_entry_array.  After the second pass, creates the links
   between the entries of dwarf_entry_array and fills in their fields.  */
void
fjalar_debug_info_end (bool do_loc, unsigned int num_units)
{
  if (do_loc)
    {
      FJALAR_DPRINTF ("Number of relevant entries: %lu\n\n",
		      num_relevant_entries);
      dwarf_entry_array_size = num_relevant_entries;
      initialize_dwarf_entry_array (num_relevant_entries);
      initialize_compile_unit_array (num_units);
      next_entry_index = 0;
      cur_comp_unit = NULL;
    }
  else if (num_relevant_entries)
    {
      finish_dwarf_entry_array_init ();
      num_relevant_entries = 0;
    }
}

/* Line number programs.  */

/* The .debug_line offset of the line number program whose header
   display_debug_lines_raw is reading.  */
static unsigned long line_table_offset;
/* The names in the directory table of that header, as char *.  */
static XArray *line_dir_table;
/* The full names in the file name table of that header, as char *.  */
static XArray *line_file_table;

/* Starts the header of the line number program at OFFSET in the
   .debug_line section.  */
void
fjalar_start_line_table (unsigned long offset)
{
  line_table_offset = offset;
  line_dir_table = VG_(newXA) (VG_(malloc), "display_debug_lines.0",
			       VG_(free), sizeof (char *));
  line_file_table = VG_(newXA) (VG_(malloc), "display_debug_lines.1",
				VG_(free), sizeof (char *));
}

/* Records NAME, the next entry of the directory table.  */
void
fjalar_record_dir_name (const unsigned char *name)
{
  VG_(addToXA) (line_dir_table, &name);
}

/* Records NAME, the next entry of the file name table, whose directory is
   entry DIR_INDEX of the directory table.  Entry 0 is the compilation
   directory, and the directory table starts with entry 1.  */
void
fjalar_record_file_name (const unsigned char *name, dwarf_vma dir_index)
{
  const char *file_name = (const char *) name;
  const char *dir_name = NULL;
  unsigned int dir_name_len = 0;
  unsigned int full_name_len;
  char *full_name;

  if (dir_index > 0)
    {
      dir_name = *(char **) VG_(indexXA) (line_dir_table, dir_index - 1);
      dir_name_len = VG_(strlen) (dir_name);
    }
  full_name_len = VG_(strlen) (file_name) + dir_name_len + 1 + 1;
  full_name = VG_(calloc) ("debug_display_lines.2", 1, full_name_len);
  VG_(strncpy) (full_name, "", full_name_len);
  if (dir_name)
    {
      VG_(strcat) (full_name, dir_name);
      VG_(strcat) (full_name, "/");
    }
  VG_(strcat) (full_name, file_name);
  VG_(addToXA) (line_file_table, &full_name);
}

/* Ends the file name table of the header, and harvests it.  */
void
fjalar_end_file_name_table (void)
{
  harvest_file_name_table (line_table_offset, line_file_table);
  VG_(deleteXA) (line_dir_table);
  line_dir_table = NULL;
  line_file_table = NULL;
}

/* The address of the last row that fjalar_record_line_advance or
   fjalar_record_line_copy recorded.  */
static dwarf_vma last_line_address = 0;

/* Records in next_line_addr that ADDRESS is the next address of a line
   after the last recorded one.  display_debug_lines_raw calls this when an
   opcode advances the address of the line number state machine to ADDRESS.
   It does not call it for DW_LNS_const_add_pc, which more often than not
   advances to an illegal instruction address.  DW_LNS_const_add_pc is a
   single-byte opcode, designed to save space, that advances the address by
   a fixed amount (17 bytes on x86-64), and it seems to be always followed
   by a special opcode that sets the address correctly.  (markro)  */
void
fjalar_record_line_advance (dwarf_vma address)
{
  genputtable (next_line_addr,
	       (void *) (ptrdiff_t) last_line_address,
	       (void *) (ptrdiff_t) address);
  last_line_address = address;
}

/* Records in next_line_addr that ADDRESS is the next address of a line
   after the last recorded one, for DW_LNS_copy, which appends a row to the
   line number table.
   However, there seems to be a bug in gcc that emits a DW_LNS_copy even if
   the address has not advanced.  According to the DWARF specification, the
   addresses only increase, so this skips the copy in that case.  (markro
   11/04/2014)  It turns out that some uses of template classes can cause
   gcc to make the next address be before the current one, so this skips
   that copy too.  (markro 11/12/2014)  */
void
fjalar_record_line_copy (dwarf_vma address)
{
  if (last_line_address < address)
    genputtable (next_line_addr,
		 (void *) (ptrdiff_t) last_line_address,
		 (void *) (ptrdiff_t) address);
  last_line_address = address;
}

/* Location lists.  */

/* The address that a linker writes into .debug_loc (and .debug_ranges) in
   place of a relocation against a section it discarded, such as the copy
   of an inlinable function that lost out to an identical copy in another
   compilation unit.  The value 0 cannot serve as that marker, because a
   pair of zero addresses terminates a location list; a linker uses 1
   instead.  */
#define TOMBSTONE_ADDRESS 1

/* True if the current base address of the location list that
   display_loc_list is reading is a tombstone.  */
static bool loc_list_base_is_tombstone;

/* Records ADDRESS as the base address of the location list, from a base
   address selection entry.  */
void
fjalar_record_loc_list_base_address (dwarf_vma address)
{
  loc_list_base_is_tombstone = (address == TOMBSTONE_ADDRESS);
}

/* Returns a new location list entry, for the location list at OFFSET in
   the .debug_loc section, whose addresses are BEGIN through END.  */
location_list *
fjalar_new_loc_list_entry (dwarf_vma offset, dwarf_vma begin, dwarf_vma end)
{
  location_list *ll = VG_(calloc) ("dwarf.c: display_loc_list",
				   sizeof (location_list), 1);
  ll->offset = offset;
  ll->begin = begin;
  ll->end = end;
  return ll;
}

/* Harvests LL, an entry of the location list at OFFSET in the .debug_loc
   section, and takes ownership of it.  A tombstone base address means
   that the entry describes code that the linker discarded, so the entry's
   addresses are meaningless, and Fjalar ignores the entry.  */
void
fjalar_harvest_loc_list_entry (location_list *ll, dwarf_vma offset)
{
  if (loc_list_base_is_tombstone)
    VG_(free) (ll);
  else
    harvest_location_list_entry (ll, offset);
}

// Comparison function for VG_(ssort) on location list offsets.
static Int
compare_loc_offsets (const void *a, const void *b)
{
  dwarf_vma va = *(const dwarf_vma *) a;
  dwarf_vma vb = *(const dwarf_vma *) b;
  return (va > vb) - (va < vb);
}

/* Fjalar's version of display_debug_loc, which debug_displays names for
   the .debug_loc and .debug_loclists sections.  It is much simpler than
   display_debug_loc.  It reads each location list at an offset that a
   DW_AT_location (or similar) attribute names, ignoring anything else in
   the section, such as the location view pairs (DW_AT_GNU_locviews) that
   GCC emits for optimized code.  It does not support DWARF 5
   .debug_loclists:  it reads only the .debug_loc section, and only for
   compilation units before DWARF 5.  */
int
fjalar_display_debug_loc (struct dwarf_section *section, void *file)
{
  unsigned char *start, *vstart = NULL;
  unsigned long bytes;
  unsigned char *section_begin = section->start;
  unsigned int i;
  unsigned int j;
  bytes = section->size;
  bool is_loclists = VG_(strstr) (section->name, "debug_loclists") != NULL;

  if (bytes == 0) {
      FJALAR_DPRINTF (_("\nThe %s section is empty.\n"), section->name);
      return 0;
  }

  if (load_debug_info (file) == 0) {
      warn (_("Unable to load/parse the .debug_info section, so cannot interpret the %s section.\n"),
	    section->name);
      return 0;
  }

  if (is_loclists) {
      FJALAR_DPRINTF (_("\nFjalar does not read the %s section.\n"), section->name);
      return 1;
  }

      printf (_("Contents of the .debug_loc section:\n\n"));
      printf (_("    Offset   Begin    End      Expression\n"));

  for (i = 0; i < num_debug_info_entries; i++) {
      unsigned long base_address = debug_information [i].base_address;
      unsigned int num_loc_offsets = debug_information [i].num_loc_offsets;
      dwarf_vma *loc_offsets;

      // A DWARF 5 compilation unit's location lists are in .debug_loclists.
      if (num_loc_offsets == 0 || debug_information [i].dwarf_version >= 5)
        continue;

      // Several attributes can name the same location list; read it once.
      // Sort a copy, because debug_information [i].loc_offsets is in
      // attribute order.
      loc_offsets = (dwarf_vma *) xcmalloc (num_loc_offsets, sizeof (*loc_offsets));
      VG_(memcpy) (loc_offsets, debug_information [i].loc_offsets,
                   num_loc_offsets * sizeof (*loc_offsets));
      VG_(ssort) (loc_offsets, num_loc_offsets, sizeof (*loc_offsets),
                  compare_loc_offsets);

      for (j = 0; j < num_loc_offsets; j++) {
          unsigned long offset = loc_offsets [j];

          if (j > 0 && offset == loc_offsets [j - 1])
            continue;

          if (offset >= bytes)
            {
              warn (_("Offset 0x%lx is bigger than .debug_loc section size.\n"),
                    offset);
              continue;
            }

          start = section_begin + offset;
          loc_list_base_is_tombstone = false;
          display_loc_list (section, &start, i, offset, base_address, &vstart, 0);
      }

      VG_(free) (loc_offsets);
  }

      putchar ('\n');
  return 1;
}
