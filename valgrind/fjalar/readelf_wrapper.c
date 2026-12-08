/*
   This file is part of Fjalar, a dynamic analysis framework for C/C++
   programs.

   Copyright (C) 2007-2026 University of Washington Computer Science & Engineering Department,
   Programming Languages and Software Engineering Group

   Copyright (C) 2004-2006 Philip Guo (pgbovine@alum.mit.edu),
   MIT CSAIL Program Analysis Group

   fjalar_process_file is adapted from process_file and process_object,
   fjalar_process_section_contents from process_section_contents, and
   fjalar_display_debug_section from display_debug_section, in Binutils'
   binutils/readelf.c, which is
   Copyright (C) 1998-2022 Free Software Foundation, Inc.

   This program is free software; you can redistribute it and/or
   modify it under the terms of the GNU General Public License as
   published by the Free Software Foundation; either version 3 of the
   License, or (at your option) any later version.
*/

/* Fjalar compiles readelf.c, its copy of Binutils' readelf.c, by compiling
   this file, which includes it.  The code after the #include is in the same
   translation unit as readelf.c, so it can call readelf.c's static
   functions and use its static variables.  Fjalar code here instead of in
   readelf.c cannot conflict with upstream changes when a newer version of
   Binutils is merged into readelf.c.

   readelf.c calls Fjalar's hooks, which harvest the information that Fjalar
   needs as readelf.c displays it.  Each hook in readelf.c is a single line,
   which calls one of the functions that this file defines and typedata.h
   declares.  */

#include "readelf.c"

/* sysdep.h disables -Wunused-function for the copy of Binutils code, but
   Fjalar's code below should get the warning.  GCC applies a diagnostic
   pragma by source location, so this one does not affect the code above.  */
#pragma GCC diagnostic warning "-Wunused-function"

/* Harvests the address of the symbol PSYM, whose name is in STRTAB, if it
   is an object or a function, so that Fjalar can get the addresses of
   global and C++ static class variables and of non-static functions.  (The
   DWARF information gives the address of a function too, but the symbol
   table is a good sanity check.)  As heuristics, ignores a hidden symbol
   and a symbol whose value is 0, which is probably useless.  */
void
fjalar_harvest_symbol (const Elf_Internal_Sym *psym, const char *strtab)
{
  char *symbol_name;

  if ((ELF_ST_TYPE (psym->st_info) != STT_OBJECT
       && ELF_ST_TYPE (psym->st_info) != STT_FUNC)
      || psym->st_value == 0
      || ELF_ST_VISIBILITY (psym->st_other) == STV_HIDDEN)
    return;

  // The symbol tables take ownership of symbol_name.
  symbol_name = VG_(strdup) ("readelf.c: proc_symtable", &strtab[psym->st_name]);

  if (ELF_ST_TYPE (psym->st_info) == STT_OBJECT)
    insertIntoVariableSymbolTable (symbol_name, (void *) (ptrdiff_t) psym->st_value);
  else
    insertIntoFunctionSymbolTable (symbol_name, (void *) (ptrdiff_t) psym->st_value);
}

/* Harvests the address and size of SECTION, whose name is NAME, if it is
   the .data, .bss, .rodata, or .data.rel.ro section.  The .data.rel.ro
   section is like the .data section, but it holds globals that appear
   constant at run time but that the dynamic linker relocates first.
   (Rudd)  */
void
fjalar_harvest_section (const char *name, const Elf_Internal_Shdr *section)
{
  if (VG_(strcmp) (name, ".data") == 0)
    {
      data_section_addr = section->sh_addr;
      data_section_size = section->sh_size;
    }
  else if (VG_(strcmp) (name, ".bss") == 0)
    {
      bss_section_addr = section->sh_addr;
      bss_section_size = section->sh_size;
    }
  else if (VG_(strcmp) (name, ".rodata") == 0)
    {
      rodata_section_addr = section->sh_addr;
      rodata_section_size = section->sh_size;
    }
  else if (VG_(strcmp) (name, ".data.rel.ro") == 0)
    {
      relrodata_section_addr = section->sh_addr;
      relrodata_section_size = section->sh_size;
    }
}

/* Fjalar's version of display_debug_section.  It displays SECTION of
   FILEDATA, if it is a debugging section, which harvests its contents.
   Unlike display_debug_section, it recognizes only the uncompressed name
   of a section, and it does not free a section after displaying it,
   because Fjalar's harvested data points into some sections, such as
   .debug_str.  Before it displays the .debug_info section, it makes the
   first of process_debug_info's two passes over the section, if no pass
   has read the section yet, because display_debug_info makes only the
   second.  It returns false if the section has the NOBITS type.  */
static bool
fjalar_display_debug_section (Elf_Internal_Shdr * section, Filedata * filedata)
{
  const char *name = (section_name_valid (filedata, section)
		      ? section_name (filedata, section) : "");
  const char *print_name = printable_section_name (filedata, section);
  bfd_size_type length;
  int i;

  length = section->sh_size;
  if (length == 0)
    {
      printf (_("\nSection '%s' has no debugging data.\n"), print_name);
      return true;
    }
  if (section->sh_type == SHT_NOBITS)
    {
      /* There is no point in dumping the contents of a debugging section
	 which has the NOBITS type - the bits in the file will be random.
	 This can happen when a file containing a .eh_frame section is
	 stripped with the --only-keep-debug command line option.  */
      printf (_("section '%s' has the NOBITS type - its contents are unreliable.\n"),
	      print_name);
      return false;
    }

  if (startswith (name, ".gnu.linkonce.wi."))
    name = ".debug_info";

  for (i = 0; i < max; i++)
    if (streq (debug_displays[i].section.uncompressed_name, name))
      {
	struct dwarf_section * sec = &debug_displays [i].section;
	sec->name = sec->uncompressed_name;
	if (load_specific_debug_section ((enum dwarf_section_display_enum) i,
					 section, filedata))
	  {
	    if (i == info)
	      fjalar_load_debug_info (filedata);
	    debug_displays[i].display (sec, filedata);
	  }
	break;
      }

  return true;
}

/* Fjalar's version of process_section_contents.  It displays each
   debugging section of FILEDATA for which process_section_headers requested
   a dump, which harvests the section's contents.  process_elf_binary_data
   sets the do_debug_* flags that determine those requests, and Fjalar
   requests no other kind of dump.  It returns false if a section that it
   displayed has the NOBITS type, or if FILEDATA's dump requests name a
   section that does not exist.  */
static bool
fjalar_process_section_contents (Filedata * filedata)
{
  Elf_Internal_Shdr * section;
  unsigned int i;
  bool res = true;

  if (! do_dump)
    return true;

  initialise_dumps_byname (filedata);

  for (i = 0, section = filedata->section_headers;
       i < filedata->file_header.e_shnum && i < filedata->dump.num_dump_sects;
       i++, section++)
    {
      dump_type dump = filedata->dump.dump_sects[i];

      if (filedata->is_separate && ! process_links)
	dump &= DEBUG_DUMP;

      if (dump & DEBUG_DUMP)
	{
	  if (! fjalar_display_debug_section (section, filedata))
	    res = false;
	}
    }

  if (! filedata->is_separate)
    {
      /* Check to see if the user requested a
	 dump of a section that does not exist.  */
      for (; i < filedata->dump.num_dump_sects; i++)
	if (filedata->dump.dump_sects[i])
	  {
	    warn (_("Section %d was not dumped because it does not exist!\n"), i);
	    res = false;
	  }
    }

  return res;
}

static bool
fjalar_process_file (const char * file_name)
{
  Filedata * filedata = NULL;
  struct vg_stat statbuf;
  unsigned int i;
  bool res = true;

  SysRes sys_res = VG_(stat) (file_name, &statbuf);
  if (sr_isError(sys_res))
    {
      if (errno == 2) // ENOENT
        error (_("'%s': No such file\n"), file_name);
      else
        error (_("Could not locate '%s'.  System error message: %s\n"),
               file_name, my_strerror (errno));
      return false;
    }

  if (! VKI_S_ISREG (statbuf.mode))
    {
      error (_("'%s' is not an ordinary file\n"), file_name);
      return false;
    }

  filedata = VG_(calloc) ("readelf.c: fjalar_process_file.1", 1, sizeof * filedata);
  if (filedata == NULL)
    {
      error (_("Out of memory allocating file data structure\n"));
      return false;
    }

  filedata->file_name = file_name;
  filedata->handle = fopen (file_name, "rb");
  if (filedata->handle == NULL)
    {
      error (_("Input file '%s' is not readable.\n"), file_name);
      VG_(free) (filedata);
      return false;
    }

  filedata->file_size = (bfd_size_type) statbuf.size;

  if (! get_file_header (filedata))
    {
      error (_("%s: Failed to read file header\n"), file_name);
      fclose (filedata->handle);
      VG_(free) (filedata);
      return false;
    }

  /* Initialise per file variables.  */
  for (i = ARRAY_SIZE (filedata->version_info); i--;)
    filedata->version_info[i] = 0;

  for (i = ARRAY_SIZE (filedata->dynamic_info); i--;)
    filedata->dynamic_info[i] = 0;
  filedata->dynamic_info_DT_GNU_HASH = 0;
  filedata->dynamic_info_DT_MIPS_XHASH = 0;

  /* Process the file.  */
  if (show_name)
    FJALAR_DPRINTF (_("\nFile: %s\n"), file_name);

  //printf("before process_file_header()\n");

  if (! process_file_header (filedata))
    {
      // FJALAR_DPRINTF("failed process_file_header()\n");
      fclose (filedata->handle);
      VG_(free) (filedata);
      return false;
    }

  // FJALAR_DPRINTF("before process_section_headers()\n");

  if (! process_section_headers (filedata))
    {
      //  FJALAR_DPRINTF("failed process_section_headers()\n");
      /* Without loaded section headers we cannot process lots of things.  */
      do_unwind = do_version = do_dump = do_arch = 0;
      do_syms = do_dyn_syms = do_reloc = 0;
    }

  // FJALAR_DPRINTF("before get_program_headers()\n");

  if (! get_program_headers (filedata))
    {
      // FJALAR_DPRINTF("failed get_program_headers()\n");
      res = false;
    }

  // FJALAR_DPRINTF("before process_relocs()\n");
  if (! process_relocs (filedata))
    res = false;

//  Fjalar does not need the unwind info (do_unwind always = 0).
//if (! process_unwind (filedata))
//  res = false;

  // FJALAR_DPRINTF("before process_symbol_table()\n");
  if (! process_symbol_table (filedata))
    res = false;

  // FJALAR_DPRINTF("before process_syminfo()\n");
  if (! process_syminfo (filedata))
    res = false;

//  Fjalar does not need the version info (do_version always = 0).
//if (! process_version_sections (filedata))
//  res = false;

  // FJALAR_DPRINTF("before process_section_contents()\n");
  if (! fjalar_process_section_contents (filedata))
    res = false;

//  Fjalar does not need the notes info (do_notes always = 0).
//if (! process_notes (filedata))
//  res = false;

//  Fjalar does not need the gnu liblist info (do_arch always = 0).
//if (! process_gnu_liblist (filedata))
//  res = FALSE;

//  Fjalar does not need the arch specific info (do_arch always = 0).
//if (! process_arch_specific (filedata))
//  res = FALSE;

  VG_(free) (filedata->program_headers);
  filedata->program_headers = NULL;

  VG_(free) (filedata->section_headers);
  filedata->section_headers = NULL;

  VG_(free) (filedata->string_table);
  filedata->string_table = NULL;
  filedata->string_table_length = 0;

  if (filedata->dump.dump_sects != NULL) {
    VG_(free) (filedata->dump.dump_sects);
    filedata->dump.dump_sects = NULL;
    filedata->dump.num_dump_sects = 0;
  }

  if (filedata->dynamic_strings)
    {
      VG_(free) (filedata->dynamic_strings);
      filedata->dynamic_strings = NULL;
      filedata->dynamic_strings_length = 0;
    }

  if (filedata->dynamic_symbols)
    {
      VG_(free) (filedata->dynamic_symbols);
      filedata->dynamic_symbols = NULL;
      filedata->num_dynamic_syms = 0;
    }

  if (filedata->dynamic_syminfo)
    {
      VG_(free) (filedata->dynamic_syminfo);
      filedata->dynamic_syminfo = NULL;
    }

  if (filedata->dynamic_section)
    {
      VG_(free) (filedata->dynamic_section);
      filedata->dynamic_section = NULL;
    }

  if (filedata->section_headers_groups)
    {
      VG_(free) (filedata->section_headers_groups);
      filedata->section_headers_groups = NULL;
    }

  if (filedata->section_groups)
    {
      struct group_list * g;
      struct group_list * next;

      for (i = 0; i < filedata->group_count; i++)
        {
          for (g = filedata->section_groups [i].root; g != NULL; g = next)
            {
              next = g->next;
              VG_(free) (g);
            }
        }

      VG_(free) (filedata->section_groups);
      filedata->section_groups = NULL;
    }

  free_debug_memory ();

  fclose (filedata->handle);
  VG_(free) (filedata);
  return res;
}

// PG insert a fake main which is a hacked copy that can be called
// with a filename argument

bool
process_elf_binary_data (const HChar* filename)
{

  bool err;
  // FJALAR_DPRINTF("Entry: process_elf_binary_data\n");

  do_syms = true;
  do_dump = true;
  do_debug_info++;
  do_debug_lines++;
  do_debug_loc++;
  show_name = true;
  dump_any_debugging = true;

  // These sections are not needed to harvest data for Fjalar/Kvasir,
  // but if the user asked for --fjalar-debug-dump, display them anyway.  (markro)
  if (fjalar_debug_dump) {
      do_debug_abbrevs++;
      do_debug_aranges++;
      do_debug_frames++;
      do_debug_macinfo++;
      do_debug_pubnames++;
      do_debug_str++;
  }

  err = fjalar_process_file (filename);

  // FJALAR_DPRINTF("AFTER fjalar_process_file(0x%x)\n", filename);

  if (cmdline.dump_sects != NULL) {
    VG_(free) (cmdline.dump_sects);
    cmdline.dump_sects = NULL;
  }

  return err;
}
