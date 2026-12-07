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

/* Fjalar's replacement for Binutils' binutils/sysdep.h.

   readelf.c, dwarf.c, and elfcomm.c are copies of Binutils files, and they
   include sysdep.h first.  This file provides what they need from it, in a
   form that works in a Valgrind tool, so that the copies need fewer
   changes.  A Valgrind tool cannot call the C library, so this file maps
   each C library function that the copies call to its Valgrind equivalent.
   The macros are function-like, so they affect only a use of the name that
   is followed by "(".  They do not affect VG_(malloc), but they do affect a
   call through a structure field of the same name, such as p->free (q),
   which then fails to compile.  A use of the name that is not a call, such
   as passing free as an argument, refers to the C library function, which
   a Valgrind tool cannot use.

   Each change to a copy can conflict with a merge of a newer version of
   Binutils, so Fjalar changes the copies as little as possible.
   "Hints to modifying dwarf.c and readelf.c" in doc/valgrind-merge.texinfo
   explains these conventions:
   - Do not edit a copy to fix a warning or to replace a C library call;
     disable the warning (in this file or in fjalar.am), or map the
     function (in this file), instead.
   - Do not guard an output call; this file's output macros print only
     while a debugging option asks for the output.
   - Put new Fjalar code in a wrapper, such as readelf_wrapper.c, rather
     than in a copy.  Do not remove static from a function of a copy.
   - A hook in a copy is a single line that calls a function in a wrapper
     or in another Fjalar file.  typedata.h declares each such function
     that a wrapper defines.  The wrapper cannot declare the function
     before its #include of the copy, because the declaration needs
     fjalar_dwarf.h, which includes dwarf.h, which has no include guard.
   - Do not add a parameter to a function of a copy.  Keep the state that
     Fjalar's hooks need in the wrapper, where one hook sets the state and
     another hook reads it.
   - Prefer leaving upstream code compiled but unused to disabling it with
     #if 0.
   - A change that changes the size of Fjalar's changes to the copies also
     updates binutils-diff-size.goal; see check-binutils-diff-size.sh.

   The directory that contains this file precedes "include" on the include
   path, so this file and the others in the directory hide the Binutils
   headers of the same name.  The directory is not under "include", because
   merge-binutils.sh treats every file there as a copy of a Binutils file.  */

#ifndef FJALAR_BINUTILS_SYSDEP_H
#define FJALAR_BINUTILS_SYSDEP_H

#include "my_libc.h"
#include "pub_tool_basics.h"
#include "pub_tool_libcassert.h"
#include "pub_tool_libcbase.h"
#include "pub_tool_libcfile.h"
#include "pub_tool_libcprint.h"
#include "pub_tool_mallocfree.h"
#include <limits.h>

#include "ansidecl.h"

#define ngettext(Msgid1, Msgid2, n) \
  (n == 1 ? Msgid1 : Msgid2)
/* Binutils' sysdep.h defines N_ along with _, which my_libc.h defines.  */
#define N_(String) (String)

/* Binutils' configure defines this in config.h, which its sysdep.h
   includes.  Fjalar never follows links to separate debug info files.  */
#define DEFAULT_FOR_FOLLOW_LINKS 0

/* C library functions.  */

#define malloc(size) VG_(malloc) (__FILE__, size)
#define calloc(nmemb, size) VG_(calloc) (__FILE__, nmemb, size)
#define realloc(ptr, size) VG_(realloc) (__FILE__, ptr, size)
#define strdup(s) VG_(strdup) (__FILE__, s)
#define free(ptr) VG_(free) (ptr)

#define memcmp(s1, s2, n) VG_(memcmp) (s1, s2, n)
#define memcpy(dest, src, n) VG_(memcpy) (dest, src, n)
#define memmove(dest, src, n) VG_(memmove) (dest, src, n)
#define memset(s, c, n) VG_(memset) (s, c, n)
#define strcat(dest, src) VG_(strcat) (dest, src)
#define strchr(s, c) VG_(strchr) (s, c)
#define strcmp(s1, s2) VG_(strcmp) (s1, s2)
#define strcpy(dest, src) VG_(strcpy) (dest, src)
#define strlen(s) VG_(strlen) (s)
#define strncmp(s1, s2, n) VG_(strncmp) (s1, s2, n)
#define strncpy(dest, src, n) VG_(strncpy) (dest, src, n)
#define strnlen(s, n) VG_(strnlen) (s, n)
#define strrchr(s, c) VG_(strrchr) (s, c)
#define strstr(haystack, needle) VG_(strstr) (haystack, needle)

#define abort() my_abort ()

/* Output.  The copies of Binutils files print a dump of an ELF file's
   contents to standard output, which Fjalar prints only when a debugging
   option asks for it.  Each macro below replaces a call of an output
   function by a call of a function that writes to stdout only if
   FJALAR_BINUTILS_PRINTING is true, and that always writes to any other
   stream, such as stderr.  The functions are not guarded statements, so a
   call evaluates its arguments whether or not it prints, and a side effect
   in an argument, such as ++i, happens either way.

   FJALAR_BINUTILS_PRINTING is an expression, such as fjalar_debug, that is
   true while the file that includes this one should print.  fjalar.am
   defines it for each such file.  my_libc.h defines putc and putchar as
   macros that call fputc, so the fputc macro redirects them too.  */

#ifndef FJALAR_BINUTILS_PRINTING
#error "fjalar.am does not define FJALAR_BINUTILS_PRINTING for this file"
#endif

/* --fjalar-debug, which fjalar_include.h also declares.  elfcomm.c
   includes no Fjalar header.  */
extern Bool fjalar_debug;

static __inline__ int fjalar_binutils_printf (Bool printing,
                                              const char *format, ...)
  ATTRIBUTE_PRINTF (2, 3);
static __inline__ int
fjalar_binutils_printf (Bool printing, const char *format, ...)
{
  va_list args;
  int result;

  if (!printing)
    return 0;
  va_start (args, format);
  result = vprintf (format, args);
  va_end (args);
  return result;
}

static __inline__ int fjalar_binutils_fprintf (Bool printing, FILE *stream,
                                               const char *format, ...)
  ATTRIBUTE_PRINTF (3, 4);
static __inline__ int
fjalar_binutils_fprintf (Bool printing, FILE *stream, const char *format, ...)
{
  va_list args;
  int result;

  if (!printing && stream == stdout)
    return 0;
  va_start (args, format);
  result = vfprintf (stream, format, args);
  va_end (args);
  return result;
}

static __inline__ int
fjalar_binutils_fputc (Bool printing, int c, FILE *stream)
{
  if (!printing && stream == stdout)
    return c;
  return fputc (c, stream);
}

static __inline__ int
fjalar_binutils_fputs (Bool printing, const char *s, FILE *stream)
{
  if (!printing && stream == stdout)
    return 0;
  return fputs (s, stream);
}

static __inline__ int
fjalar_binutils_puts (Bool printing, const char *s)
{
  if (!printing)
    return 0;
  return puts (s);
}

#define printf(...) \
  fjalar_binutils_printf (FJALAR_BINUTILS_PRINTING, __VA_ARGS__)
#define fprintf(stream, ...) \
  fjalar_binutils_fprintf (FJALAR_BINUTILS_PRINTING, stream, __VA_ARGS__)
#define fputc(c, stream) \
  fjalar_binutils_fputc (FJALAR_BINUTILS_PRINTING, c, stream)
#define fputs(s, stream) \
  fjalar_binutils_fputs (FJALAR_BINUTILS_PRINTING, s, stream)
#define puts(s) fjalar_binutils_puts (FJALAR_BINUTILS_PRINTING, s)

/* Warnings that only the copies of Binutils files trigger.  Fixing them
   would change the copies, and each change makes merging a newer version of
   Binutils harder.  fjalar.am disables -Wformat-signedness for them, because
   a pragma cannot.
   -Wunused-function warns about an upstream function that Fjalar compiles
   but never calls, such as process_lto_symbol_tables, or that a wrapper,
   such as readelf_wrapper.c, replaces with Fjalar's version, such as
   display_debug_section.  The upstream function stays unchanged and
   compiled, but unused, so that a merge of a newer version of Binutils
   does not conflict with Fjalar's version or with an #if 0 around the
   function.  It must still link:  for example, dwarf_wrapper.c defines
   find_cu_tu_set, which the unused display_debug_section calls, because
   dwarf.c disables upstream's.
   dwarf_wrapper.c and readelf_wrapper.c re-enable -Wunused-function after
   the #include, for Fjalar's code.  */

#pragma GCC diagnostic ignored "-Wdiscarded-qualifiers"
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-variable"

#endif /* FJALAR_BINUTILS_SYSDEP_H */
