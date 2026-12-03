/*
   This file is part of Fjalar, a dynamic analysis framework for C/C++
   programs.

   Copyright (C) 2007-2026 University of Washington Computer Science & Engineering Department,
   Programming Languages and Software Engineering Group

   Copyright (C) 2004-2006 Philip Guo (pgbovine@alum.mit.edu),
   Copyright (C) 2008-2009 Robert Rudd (rudd@csail.mit.edu),
   MIT CSAIL Program Analysis Group

   This program is free software; you can redistribute it and/or
   modify it under the terms of the GNU General Public License as
   published by the Free Software Foundation; either version 2 of the
   License, or (at your option) any later version.
*/

/* fjalar_dwarf:
   Aspects of the DWARF debugging information that are particularly
   relevant for fjalar.
*/

#ifndef FJALAR_DWARF_H
#define FJALAR_DWARF_H

#include "pub_tool_basics.h"

// dwarf.h's report_leb_status uses _ and elfcomm.h's error.
#include "my_libc.h"
#include "bfd.h"
#include "elfcomm.h"
// dwarf.h has no include guard, and readelf.c and dwarf.c include it
// before this file.  dwarf.h defines READ_ULEB.
#ifndef READ_ULEB
#include "dwarf.h"
#endif
#include "dwarf2.h"

// Vendor specific extensions to the DWARF spec
#define DW_OP_list (DW_OP_lo_user+1)

// Type information data structures
#define MAX_DWARF_OPS  10

typedef struct _dwarf_location {
  unsigned int atom;
  long long atom_offset;
} dwarf_location;

// A conversion between DWARF location atoms and a string representation
const char* location_expression_to_string(enum dwarf_location_atom op);

// DWARF_FP_REG is the DWARF register number of the frame pointer.
// FJALAR_NUM_DWARF_REGS is one more than the largest DWARF register
// number that Fjalar can read; it must equal the number of entries in
// dwarf_reg_guest_offsets in fjalar_main.c.
#if defined(VGA_amd64)
#define DWARF_FP_REG 6
#define FJALAR_NUM_DWARF_REGS 16
#elif defined(VGA_x86)
#define DWARF_FP_REG 5
#define FJALAR_NUM_DWARF_REGS 9
#else
#error "Fjalar supports only amd64 and x86"
#endif

// Returns True if Fjalar can read the register with the given DWARF
// register number.
static __inline__ Bool dwarf_reg_is_readable(UInt regNum) {
  return regNum < FJALAR_NUM_DWARF_REGS;
}

// The kinds of operation in the location expression of a formal
// parameter.  visitVariableGroup evaluates every kind except
// LOC_OP_UNSUPPORTED and LOC_OP_IGNORED.
typedef enum {
  LOC_OP_UNSUPPORTED,  // any operation not listed below
  LOC_OP_IGNORED,      // DW_OP_nop and DW_OP_piece, which Fjalar ignores
  LOC_OP_DEREF,        // DW_OP_deref
  LOC_OP_PLUS_UCONST,  // DW_OP_plus_uconst
  LOC_OP_REG,          // DW_OP_reg0..DW_OP_reg31 (not DW_OP_regx), for a register Fjalar can read
  LOC_OP_BREG,         // DW_OP_breg0..DW_OP_breg31 (not DW_OP_bregx), for a register Fjalar can read
  LOC_OP_FBREG         // DW_OP_fbreg
} location_op_kind;

// Returns the kind of op.  decode_location_expression marks a formal
// parameter's location unsupported if it contains an op of kind
// LOC_OP_UNSUPPORTED, so visitVariableGroup never evaluates such an op.
// decode_location_expression records, in a formal parameter's location, only
// the ops that visitVariableGroup can evaluate and the register operations
// (DW_OP_reg* and DW_OP_breg*) for a register that Fjalar cannot read.
//
// DW_OP_const* and DW_OP_lit* are unsupported:  the evaluator has no operand
// stack, so a constant is useful to it only as an absolute address, which
// Fjalar does not support (just as it does not support DW_OP_addr).
//
// A register operation (DW_OP_reg* or DW_OP_breg*) is supported only if
// Fjalar can read the register; Fjalar saves such a register, with its A and
// V bits and DynComp tags, at function entrance.  extractOneFormalParameterVar
// further restricts which locations that use DW_OP_reg* it accepts.
//
// For LOC_OP_REG and LOC_OP_BREG, callers compute the register number as
// op - DW_OP_reg0 or op - DW_OP_breg0, which is readable because
// DW_OP_regx and DW_OP_bregx are excluded and because of the checks below.
static __inline__ location_op_kind location_op_kind_of(enum dwarf_location_atom op) {
  if ((op >= DW_OP_reg0) && (op <= DW_OP_reg31)) {
    return (dwarf_reg_is_readable(op - DW_OP_reg0)
            ? LOC_OP_REG : LOC_OP_UNSUPPORTED);
  }
  if ((op >= DW_OP_breg0) && (op <= DW_OP_breg31)) {
    return (dwarf_reg_is_readable(op - DW_OP_breg0)
            ? LOC_OP_BREG : LOC_OP_UNSUPPORTED);
  }
  if (op == DW_OP_deref) {
    return LOC_OP_DEREF;
  }
  if (op == DW_OP_plus_uconst) {
    return LOC_OP_PLUS_UCONST;
  }
  if (op == DW_OP_fbreg) {
    return LOC_OP_FBREG;
  }
  if ((op == DW_OP_nop) || (op == DW_OP_piece)) {
    return LOC_OP_IGNORED;
  }
  return LOC_OP_UNSUPPORTED;
}

// True while process_debug_info in dwarf.c reads a section without
// displaying it, that is, while its do_loc parameter is true.  For example,
// load_debug_info calls process_debug_info that way.
extern Bool fjalar_dwarf_loading;

// True while dwarf.c should print its dump of the debugging information.
// fjalar.am makes it dwarf.c's FJALAR_BINUTILS_PRINTING, which the shim
// sysdep.h uses.
#define FJALAR_DWARF_PRINTING (fjalar_debug_dump && !fjalar_dwarf_loading)

static __inline__ Bool fjalar_dwarf_set_loading(Bool loading) {
  Bool saved = fjalar_dwarf_loading;
  fjalar_dwarf_loading = loading;
  return saved;
}

static __inline__ void fjalar_dwarf_restore_loading(Bool *saved) {
  fjalar_dwarf_loading = *saved;
}

// Set fjalar_dwarf_loading to LOADING until the enclosing block exits by
// any path, such as a return statement, and then restore its previous
// value.  Write it among the declarations at the start of a block.
#define FJALAR_DWARF_SET_LOADING(loading)                         \
  Bool fjalar_dwarf_saved_loading                                 \
    __attribute__ ((cleanup (fjalar_dwarf_restore_loading)))      \
    = fjalar_dwarf_set_loading(loading)

#endif /* FJALAR_DWARF_H */
