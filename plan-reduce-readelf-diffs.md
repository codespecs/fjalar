# Plan: reduce Fjalar's differences from Binutils' readelf code

Goal: make future Binutils upgrades (see `plan-upgrade-readelf.md`) cheaper by
shrinking Fjalar's diff against the pristine Binutils files.  Merge conflicts
happen where Fjalar's diff and upstream's diff touch nearby lines, so every
Fjalar-changed line that does not need to be in a vendored file is a future
conflict.

## Current state (against pristine 2.39)

Output of `./merge-binutils.sh --trial 2.47` on 2026-12-03, at `0434ef50`:

| File        | Changes | Added | Removed | Conflicts |
| ----------- | ------: | ----: | ------: | --------: |
| `dwarf.c`   |     335 |  1089 |     149 |       111 |
| `readelf.c` |     152 |   573 |      88 |        44 |
| `elfcomm.c` |       3 |    17 |       0 |         0 |
| `elfcomm.h` |       2 |     4 |       0 |         0 |
| `dwarf.h`   |       1 |     3 |       0 |         1 |
| `bucomm.h`  |       1 |     2 |       0 |         1 |
| total       |     494 |  1688 |     237 |       157 |

"Changes" is the number of runs of consecutive changed lines.  "Conflicts"
is the number of conflicts in a merge of 2.47.

### Categories of changes

The remaining changed lines fall into these categories, roughly in
decreasing order of how cheaply they can be eliminated.

1. **Output suppression**: `printf`/`putchar` -> `FJALAR_DPRINTF` in
   `readelf.c` (89 lines); `if (fjalar_debug_dump)` inserted before
   `printf` in `dwarf.c` (122 lines); side-effecting arguments hoisted
   out of `printf` calls; an `ok_to_print` parameter threaded through
   `display_block`, `read_and_print_leb128`, `display_discr_list`, and
   `get_type_signedness`.  Phase 2 removes this category.
2. **Warning fixes and cosmetic edits**: format changes in lines that Phase 2
   changes, real fixes (such as `%*s` -> `%.*s` in the `DW_MACINFO_*`
   output, which fixes an upstream bug that 2.47 still has), the `entry` ->
   `ab_entry` rename, and explanatory comment blocks.  The rename avoids
   shadowing Fjalar's `entry` parameter (category 7), and the comment blocks
   remain until Phase 3 moves them.
3. **Visibility changes**: `static` removed from functions that Fjalar calls
   (`slurp_rela_relocs`, `get_32bit_elf_symbols`, `get_TAG_name`, the
   `init_dwarf_regnames_*` functions, ...), plus forward declarations to
   avoid `-Wmissing-prototypes`.
4. **Duplicated infrastructure**: `xmalloc`/`xcalloc`/`xrealloc` defined in
   `dwarf.c`, with the `PTR` definition that only they use, and an
   `xcalloc` declaration added to `bucomm.h`.
5. **Fjalar code appended to or replacing upstream code**:
   `fjalar_process_file` (about 200 lines at the end of `readelf.c`), a
   rewritten `display_debug_loc` with the original under `#if 0`, and a
   replaced loop in `process_section_contents`.
6. **`#if 0` blocks**: 36 in `readelf.c` and 31 in `dwarf.c`, for code that
   Fjalar does not need, that targets other architectures, or that is
   guarded by a `do_*` flag that Fjalar never sets.  `elfcomm.c` and
   `elfcomm.h` each have one, around the archive code.
7. **Harvesting hooks and semantic changes**: calls into `typedata.c` and
   friends; the `entry`/`pass2`/`ok_to_harvest`/`ll` parameters threaded
   through `decode_location_expression`, `read_and_display_attr_value`, and
   `read_and_display_attr`; DWARF 5 restrictions; location-list and
   location-view handling.  These are Fjalar's reason for existing, but their
   footprint can shrink.

Some changes stay on purpose.  The Fjalar copyright notices at the top of
`readelf.c`, `dwarf.c`, and `elfcomm.c` record that Fjalar modified those
files, which section 2(a) of the GPL version 2 requires; do not remove them
to shrink the diff.

## Strategy

Do all the reductions before the 2.47 upgrade, as a series of small PRs
against the current 2.39-based code.  Each PR is a refactoring that is
verifiable on its own, whereas merge conflicts can only be verified all
together.  Each PR preserves behavior, except for any output change that it
intends and its description states.  Each PR also lowers the conflict count
of the 2.47 merge and of every later merge.

Measure after each PR.  The trial-merge numbers decide only how far to take
Phase 4 and the parameter-threading step of Phase 3, not whether to do the
other phases.

## Tools

1. `./merge-binutils.sh --trial NEWVER` reports the size of Fjalar's changes
   to the old version (as in the table above) and the number of conflicts
   that a merge of NEWVER would have, per file.  It merges in memory with
   `git merge-tree`, so it changes neither the work tree nor any ref, and it
   measures uncommitted changes to tracked files too.  It ignores untracked
   files, so `git add` a newly vendored file before measuring.  It takes a
   few seconds.  With NEWVER equal to the old version, it reports only the
   size of the changes.
2. `./compare-debug-output.sh DIR` compiles the C and C++ programs in
   `valgrind/fjalar/tests/` several ways, runs Fjalar with `--no-dyncomp` and
   `--decls-only` on each of them with no debugging option, with
   `--fjalar-debug-dump`, and with `--fjalar-debug`, and compares the
   output with a baseline that an earlier run saved.  Category 1 changes in
   particular must leave this output identical, and `./test-kvasir.sh` only
   checks the `.decls` and `.dtrace` output.  Running each configuration
   separately catches a `printf` that is now guarded by the wrong flag.

Verification for every PR:

- `./compare-warnings.sh --binutils BEFORE.log AFTER.log` and
  `./compare-warnings.sh BEFORE.log AFTER.log` report no new warnings, where
  the two logs are from full builds before and after the change.  The
  `--binutils` run alone misses a warning whose location is a macro defined
  in a non-Binutils header, such as `_` in `my_libc.h`.
- `./test-kvasir.sh` results are unchanged.
- `./compare-debug-output.sh DIR`, with a baseline saved in DIR before the
  change, shows no differences, except intended ones.  If it shows intended
  ones, check that it shows nothing else, then run
  `./compare-debug-output.sh --update DIR` to make the new output the
  baseline for the next PR.
- `./check-hook-counts.sh` reports no changes, or each one is explained (the
  script needs updating when hooks move; see Phase 3).
- CI passes on Ubuntu and Rocky Linux.

## Phase 2: output suppression without editing each `printf` (medium risk)

In the shim, redirect every standard-output function that the vendored files
call to a function.  For example:

```c
#define printf(...) fjalar_binutils_printf (FJALAR_BINUTILS_PRINTING, __VA_ARGS__)
```

Declare each replacement that takes a format with `ATTRIBUTE_PRINTF`, such
as `ATTRIBUTE_PRINTF (2, 3)` for `fjalar_binutils_printf`, so that GCC still
checks the format of every call in the vendored files.  Without the
attribute, the redirection turns off that checking, which has found real
bugs in Fjalar's changes.

The functions to redirect are `printf`, `putchar`, `putc`, `fputc`, `fputs`,
`puts`, and `fprintf`.  `my_libc.h` defines `putchar(c)` as
`fputc(c,stdout)` and `putc(c,stream)` as `fputc(c,stream)`, so redirecting
`fputc` covers both macros; a shim that redefines either one must `#undef`
it first.  `readelf.c` passes `stdout` to `fputs` (103 times), `fputc` (12),
`putc` (6), and `fprintf` (4), and `error` and `warn` in `elfcomm.c` pass
`stderr`, so the replacements of the functions that take a stream compare it
with `stdout` at run time and pass any other stream through unchanged.
`readelf.c` calls `puts` 11 times and `dwarf.c` once; all but 2 of the
calls are under `#if 0`.

The function prints only if its first argument is true.  Because it is a
function rather than a guarded statement, it evaluates its arguments
whether or not it prints, so side effects inside upstream `printf` arguments
happen as upstream intends, and no hoisting is needed.

`FJALAR_BINUTILS_PRINTING` differs per file, but all three files include the
same shim `sysdep.h`.  So `fjalar.am` defines it per object file with GNU make
target-specific variables, as it adds `-Wno-format-signedness`, and
`sysdep.h` reports an error if it is undefined:

- For `readelf.c`, it is `fjalar_debug`.
- For `dwarf.c`, it is a global flag that is `fjalar_debug_dump && pass2`
  within `process_debug_info` and `fjalar_debug_dump` elsewhere.
  `process_debug_info` sets the flag for each pass and restores its previous
  value on return, because callers such as `display_debug_aranges` call
  `load_debug_info`, which can run the first pass, and then print.  Outside
  `process_debug_info`, the only compiled code that passes a `pass2`
  argument is in `display_loc_list` and `display_debug_frames`, which pass
  `PASS_2` to `decode_location_expression`, so `fjalar_debug_dump` is the
  right value there.  The other calls of `read_and_display_attr_value` and
  `decode_location_expression` outside `process_debug_info` (in
  `display_formatted_table`, `display_debug_lines_decoded`,
  `display_debug_macro`, `display_loclists_list`, `display_loc_list_dwo`,
  `display_offset_entry_loclists`, and `display_debug_names`) are under
  `#if 0`, and they pass none of Fjalar's arguments.
- For `elfcomm.c`, it is `fjalar_debug`.  Its only `printf` is in the archive
  code, which Fjalar disables (category 6).

One output change is intended.  For `DW_OP_entry_value`,
`decode_location_expression` calls itself with `pass2` equal to 0, so
Fjalar does not print the nested expression.  With the global flag,
`--fjalar-debug-dump` prints it, as upstream does.

This removes the `FJALAR_DPRINTF` substitutions, the `if (fjalar_debug_dump)`
guards, the `if (fjalar_debug_dump && pass2)` guards in
`read_and_display_attr`, the hoisted arguments, the `ok_to_print`
parameters, and the existing local `#define printf` trick in `dwarf.c`
(about 300 changed lines).

It also removes two related edits in `process_debug_info`.  Fjalar added
`|| (!fjalar_debug_dump)` to the test that sets `do_printing`, and it passes
`do_loc` to `read_and_display_attr` instead of upstream's
`do_loc || ! do_printing`, so that a DIE is harvested even when it is not
printed.  Fjalar never sets `dwarf_start_die` or `dwarf_cutoff_level`, so
without the added test `do_printing` is always true, and upstream's
argument equals `do_loc`.  Then `do_printing` guards only output, which the
redirection already suppresses, and both lines can be upstream's again.

The redirection also prevents output that a guard misses.  For example,
`display_loc_list` in `dwarf.c` printed "[without DW_AT_frame_base]" and
"(start == end)" (with `printf` and `fputs`) without any debugging option,
for some optimized programs (fixed in #187).  As another example, a
`puts ("")` in `process_syminfo` in `readelf.c` has no guard.

Risks and checks:

- Performance: arguments such as `dwarf_vmatoa (...)` are now evaluated even
  when not printing.  Measure Fjalar's startup time on a large binary.  If it
  is too slow, use a macro that skips evaluating the arguments, and keep the
  existing hoists only where arguments have side effects.
- An argument that is unsafe to evaluate in Fjalar's configuration (for
  example, it reads data that Fjalar did not load).  The Kvasir tests and the
  debug-dump comparison would show a crash or a difference.
- `-Wshadow` is on, so a file-scope flag cannot be shadowed by a local of the
  same name; use distinct names.

## Phase 3: move Fjalar code out of vendored files (medium risk, high payoff)

1. **Wrapper translation units.**  Compile `fjalar_readelf.c`, which
   `#include`s `readelf.c`, instead of compiling `readelf.c` directly; do the
   same for `dwarf.c` and `elfcomm.c`.  Edit `FJALAR_SOURCES_COMMON` in
   `fjalar.am` (not `Makefile.am`, which is regenerated).  Also move the
   per-object settings in `fjalar.am` (`-Wno-format-signedness`, and
   `FJALAR_BINUTILS_PRINTING` from Phase 2) from the vendored files' object
   files to the wrappers' object files, such as `fjalar_readelf.o`; they
   then apply to the Fjalar code in each wrapper too.  (A
   `#pragma GCC diagnostic ignored "-Wformat-signedness"` has no effect, so
   that flag cannot move into a header.)  Code before the `#include`
   (declarations, helpers) and after it (definitions that need the file's
   statics) lives in a Fjalar-owned file.  Then:
   - Restore `static` on every function (category 3).  Code in the wrapper
     is in the same translation unit as the vendored file, so it can call
     the `static` functions and set the `static` variables directly.  Only a
     function that another Fjalar file (such as `typedata.c` or
     `fjalar_main.c`) calls needs an extern accessor, which the wrapper
     defines after the `#include`.  This also removes the forward
     declarations that exist only for `-Wmissing-prototypes`, and the
     `dwarf.h` declarations of `init_dwarf_regnames_i386` and friends.
   - Disable `-Wunused-function` for the vendored files, as the shim
     `sysdep.h` disables `-Wunused-variable`.  A function that is `static`
     again and whose only callers are under `#if 0` is otherwise reported as
     unused, and so is each upstream function that step 2 leaves unused.
   - Move `fjalar_process_file` and the other appended Fjalar code to the
     wrapper.
   - Move `xmalloc`/`xcalloc`/`xrealloc` to the wrapper or to `my_libc.c`,
     with `void *` instead of `PTR`, and remove the `PTR` definition from
     `dwarf.c`.  Remove the `xcalloc` declaration added to `bucomm.h` if it
     is then unneeded.
2. **Replaced functions** (category 5).  Give Fjalar's versions their own
   names, in the wrapper, and leave the upstream versions unchanged and
   unused, instead of under a large `#if 0`:
   - Fjalar's `display_debug_loc`: change only the `debug_displays` table
     entries that refer to it.
   - `process_section_contents`, whose loop Fjalar replaced: its only
     compiled caller is `fjalar_process_file` (the calls in
     `process_object` are under `#if 0`), which step 1 moves to the
     wrapper.  So a copy of the whole function under a Fjalar name, in the
     wrapper, needs no edit to a vendored line.  Upstream changes to the
     function then do not reach Fjalar's copy; check the upstream version
     for changes at each upgrade.
3. **Compact hooks** (category 7).  Make each hook a single line that
   calls a helper defined in a Fjalar file, and keep the explanatory comments
   with the helper.  For example:
   - The 4 `genputtable` blocks in `display_debug_lines_decoded` (3 of them
     followed by a commented-out debug `printf`) become one call each, such
     as `fjalar_record_line_row (&state_machine_regs);`.
   - `if (ok_to_harvest) harvest_x (entry, ...);` becomes one line.
   Never edit an upstream line to add a hook; put the hook on its own line.
   Update `check-hook-counts.sh` to count the new helper calls.
4. **Parameter threading** (category 7).  Consider replacing the `entry`,
   `pass2`, `ok_to_harvest`, and `ll` parameters, which change the signatures
   of 3 functions and 10 compiled call sites, with file-scope state that
   `process_debug_info` and `display_loc_list` set.  4 of the call sites
   never harvest: the 3 in `display_debug_frames` pass
   `PASS_2, DO_NOT_HARVEST, 0, 0`, and the recursive call for
   `DW_OP_entry_value` passes `0, 0, 0, 0`.  That recursive call must not
   harvest, so it saves and restores the state.  Upstream's own code uses
   file-scope state this way.  This is the riskiest change in the plan; do
   it last, and only if the trial merge shows that these signatures and call
   sites cause conflicts, or before Phase 4 re-enables any of the 7 calls
   under `#if 0`.

## Phase 4: `#if 0` blocks (evaluate by the trial-merge numbers)

Each `#if 0` block adds two boundary lines, which conflict when upstream edits
near them.  Much of the disabled code compiles unchanged with the shim.

- Remove the `#if 0` around code that compiles and links with the shim:
  other architectures' tables and decoders, and code guarded by a `do_*` flag
  that Fjalar never sets (`do_sections`, `do_header`, `do_version`,
  `do_unwind`, `do_arch`, ...).  Measure the size increase of the Fjalar
  binary.
- Keep code disabled where it needs something Fjalar lacks: CTF, SFrame, the
  demangler, archive handling, debuginfod, `main`/`usage`/option parsing.
- Where several `#if 0` blocks are adjacent with only unneeded code between
  them, merge them into one.

Do this phase only to the extent that the trial merge shows the boundaries
cause conflicts.  Removing a block means linking in code that Fjalar never
runs, and newly compiled code might need more shim macros or `my_libc`
functions.  A disabled block that calls `read_and_display_attr_value` or
`decode_location_expression` (see Phase 2) passes none of Fjalar's
arguments, so enabling it requires either adding them, which grows the
diff, or doing the parameter-threading step of Phase 3 first.

## Phase 5: related improvements

- **Report to Binutils (optional; the user's choice).**  Some of Fjalar's
  changes fix upstream bugs, such as `%*s` -> `%.*s` in the `DW_MACINFO_*`
  output.  Each one that upstream accepts disappears from Fjalar's diff at
  the next merge.  Reporting them is outward-facing, so it is not part of the
  plan's required work.
- **Prevent regressions.**  Add a CI job, or a check in
  `merge-binutils.sh --trial`, that reports the size of the diff against
  pristine Binutils, so that a growth is noticed in review.

## Phase 6: document the conventions

"Hints to modifying dwarf.c and readelf.c" in `doc/valgrind-merge.texinfo`
and `plan-upgrade-readelf.md` already say not to edit a vendored file to fix
a warning and not to replace a libc call.  After Phases 2 and 3, add the
remaining conventions to those hints and to the comment at the top of the
shim `sysdep.h`:

- Do not guard or replace a `printf` or other output call; the shim
  handles them, and their arguments are evaluated as upstream intends.
- Put Fjalar logic in the wrapper or in a Fjalar file; a hook in a vendored
  file is a single line that calls a helper.
- Prefer leaving upstream code compiled-but-unused to disabling it.

Also remove the texinfo hints' discussion of guarding `printf` calls and
hoisting their arguments, and the corresponding conflict-resolution
instruction in `plan-upgrade-readelf.md` ("Guard every new
`printf`/`putchar` ...; hoist side-effecting arguments").

## Order and expected payoff

| PR | Content                             | Risk   | Estimate | Actual |
| -- | ----------------------------------- | ------ | -------: | -----: |
| 6  | `printf` redirection                | medium |      300 |        |
| 7  | Wrapper translation units           | medium |      330 |        |
| 8  | Replaced functions, compact hooks   | medium |      200 |        |
| 9  | `#if 0` blocks, parameter threading | higher |        ? |        |

PRs 1 through 5 have landed.  "Estimate" is a rough estimate of the changed
lines that each PR removes from the diff, counting a line that Fjalar
replaced as one line.  "Actual" is the decrease in the number of added plus
removed lines that the trial merge reports, which counts a replaced line
twice (once added, once removed), so it runs up to twice the estimate.
Re-run the trial merge after each PR and record the results here.  Then do
the 2.47 upgrade.

Trial merges of 2.47 (`./merge-binutils.sh --trial 2.47`), cumulative:

| After               | Changes | Added | Removed | Conflicts |
| ------------------- | ------: | ----: | ------: | --------: |
| master (`0434ef50`) |     494 |  1688 |     237 |       157 |
