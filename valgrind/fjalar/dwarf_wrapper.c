/*
   This file is part of Fjalar, a dynamic analysis framework for C/C++
   programs.

   Copyright (C) 2007-2026 University of Washington Computer Science & Engineering Department,
   Programming Languages and Software Engineering Group

   This program is free software; you can redistribute it and/or
   modify it under the terms of the GNU General Public License as
   published by the Free Software Foundation; either version 2 of the
   License, or (at your option) any later version.
*/

/* Fjalar compiles dwarf.c, its copy of Binutils' dwarf.c, by compiling this
   file, which includes it, as for readelf.c; see readelf_wrapper.c.  The
   functions here give other Fjalar files access to static functions of
   dwarf.c.  */

#include "dwarf.c"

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
