# Plan: reduce Fjalar's differences from Binutils' readelf code

Goal: make future Binutils upgrades (see `plan-upgrade-readelf.md`) cheaper by
shrinking Fjalar's diff against the pristine Binutils files.  Merge conflicts
happen where Fjalar's diff and upstream's diff touch nearby lines, so every
Fjalar-changed line that does not need to be in a vendored file is a future
conflict.

## Current state (against pristine 2.39)

Output of `./merge-binutils.sh --trial 2.47` on 2026-12-07, after PR 14:

| File        | Changes | Added | Removed | Conflicts |
| ----------- | ------: | ----: | ------: | --------: |
| `dwarf.c`   |     113 |   237 |      77 |        15 |
| `readelf.c` |      53 |   123 |       4 |         4 |
| `elfcomm.c` |       3 |    17 |       0 |         0 |
| `elfcomm.h` |       2 |     4 |       0 |         0 |
| total       |     171 |   381 |      81 |        19 |

"Changes" is the number of runs of consecutive changed lines.  "Conflicts"
is the number of conflicts in a merge of 2.47.

### Categories of changes

The remaining changed lines fall into these categories, roughly in
decreasing order of how cheaply they can be eliminated.

1. **Output changes and real fixes**: changes to what the files print
   (two `error` calls in `readelf.c` that print with `FJALAR_DPRINTF`
   instead, and `"("` instead of `"\t("` before a location expression),
   real fixes (such as `%*s` -> `%.*s` in the `DW_MACINFO_*` output, which
   fixes an upstream bug that 2.47 still has), and comment blocks that
   explain semantic changes (category 4).  2.47 prints the two `error`
   messages only if `dump_reloc` is true, so the merge can restore the
   `error` calls.  PR 13 restored upstream's code where Fjalar's change
   only fixed a warning or was cosmetic (see "Phase 2").
2. **Fjalar code replacing upstream code**: Fjalar's versions of
   `display_debug_loc`, `display_debug_section`, and
   `process_section_contents` are in the wrappers.  What remains in the
   vendored files is the two `debug_displays` entries that name
   `fjalar_display_debug_loc`, and the `#if 0` around upstream's
   `display_debug_loc`, which calls functions in other `#if 0` blocks (see
   Phase 4).
3. **`#if 0` blocks**: 28 in `readelf.c` and 22 in `dwarf.c`, for code that
   Fjalar does not need, that targets other architectures, or that is
   guarded by a `do_*` flag that Fjalar never sets.  `elfcomm.c` and
   `elfcomm.h` each have one, around the archive code.
4. **Harvesting hooks and semantic changes**: each hook is a single line
   that calls a function in `typedata.c` or a `fjalar_*` function in a
   wrapper.  The rest is DWARF 5 restrictions and location-list and
   location-view handling.  These are Fjalar's reason for existing, but
   their footprint can shrink.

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
Phase 4, not whether to do the other phases.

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
   output with a baseline that an earlier run saved.  A change to output
   code in particular must leave this output identical, and
   `./test-kvasir.sh` only checks the `.decls` and `.dtrace` output.
   Running each configuration separately catches output that is now
   controlled by the wrong flag.  A change to what Fjalar allocates can
   shift the heap addresses in the `--fjalar-debug` output, such as
   `VarListPtr 0x5a594d60`; that difference is not a behavior change.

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
- `./check-hook-counts.sh` reports no changes, or each one is explained,
  such as a hook that moved into a helper in a wrapper.
- CI passes on Ubuntu and Rocky Linux.

## Phase 2: warning fixes and cosmetic edits (low risk)

PR 13 restored upstream's code in these places:

- In `readelf.c`, the declarations of `decompress_dumps`, `do_demangle`,
  `demangle_flags`, and the `dump_ctf_*` variables, which Fjalar had put in
  an `#if 0` block.  Fjalar does not use them, and the shim `sysdep.h`
  disables `-Wunused-variable`.
- In `readelf.c`'s `print_vma`, `BFD_VMA_FMT "d"`, which Fjalar had changed
  to `"u"`.  `fjalar.am` disables `-Wformat-signedness` for the copies.
- In `dwarf.c`, the arguments of 4 `printf` calls in `display_debug_frames`
  and `frame_display_row`, to which Fjalar had added casts, and the `error`
  call in `xcrealloc`, which Fjalar had replaced with `fprintf (stderr,
  ...)`.
- In `dwarf.c`, the "Unit Type" output of `process_debug_info` for a
  DWARF 5 compilation unit, which Fjalar had commented out.  This changes
  the output of `--fjalar-debug-dump` to match `readelf`'s.
- In `dwarf.c`, `display_debug_frames` without the `printf (")\n")` that
  Fjalar had added before each FDE, which printed a line that contained
  only `)`.  This changes the output of `--fjalar-debug-dump` to match
  `readelf`'s.

PR 13 removed 9 of the 35 conflicts in the trial merge of 2.47.

## Phase 3: move Fjalar code out of vendored files (medium risk, high payoff)

PR 7 made Fjalar compile each vendored file, such as `readelf.c`, by
compiling a wrapper, such as `readelf_wrapper.c`, that `#include`s it.  Code
after the `#include` is in the same translation unit as the vendored file,
so it can call the file's `static` functions.  PR 7 moved
`fjalar_process_file`, `process_elf_binary_data`, and `dwarf_reg_name` to
the wrappers, moved `xmalloc` and its relatives to `my_libc.c`, and restored
`static` on every function.

PR 8 moved Fjalar's versions of replaced functions to the wrappers, as
`fjalar_display_debug_loc`, `fjalar_display_debug_section`, and
`fjalar_process_section_contents`, and restored upstream's
`display_debug_section`, which is compiled but unused.  Upstream's
`process_section_contents` is also unused, but it still has two `#if 0`
blocks, around the HEX, RELOC, and STRING dumps and around the CTF dump.
Restoring them requires enabling `dump_section_as_bytes` and
`dump_section_as_strings`.  The shim `sysdep.h` disables `-Wunused-function`, and
`dwarf_wrapper.c` defines a `find_cu_tu_set` that returns NULL, because
Fjalar compiles with `-O0`, which emits the unused functions, and
`display_debug_section` calls `find_cu_tu_set`.  PR 8 also made each hook
a single line that calls a `harvest_*` function or a `fjalar_*` helper in a
wrapper, and moved Fjalar's state and explanatory comments to the
helpers.  `typedata.h` declares the helpers, so `check-hook-counts.sh`
counts their calls without a change.  A wrapper cannot declare them before
its `#include`, because the declarations need Fjalar's types, and
`dwarf.h`, which Fjalar's headers include, has no include guard, so it
must not be included before the vendored file includes it.

PR 10 replaced the `entry`, `pass2`, `ok_to_harvest`, and `ll` parameters,
which Fjalar had added to `decode_location_expression`,
`read_and_display_attr_value`, and `read_and_display_attr`, with state in
`dwarf_wrapper.c`, so the 3 signatures and the 10 compiled call sites are
upstream's again.  `fjalar_record_die` saves the entry of the DIE that
`process_debug_info` reads, `read_and_display_attr_value` gets it from
`fjalar_current_entry`, and `fjalar_end_die` clears it after the DIE's
attributes, so that no entry remains current after an early return of
`process_debug_info`.  The `pass2` parameter was redundant, because that
entry is NULL during the first pass.  A caller of
`decode_location_expression` that harvests begins and ends the location
expression with a hook, such as `fjalar_begin_location_expression` and
`fjalar_harvest_frame_base_expression`, and the hooks in
`decode_location_expression` read the state.  Every other caller, such as
the 3 in `display_debug_frames`, sees the default state, in which the hooks
record and harvest nothing.  The recursive call for `DW_OP_entry_value`
suspends and resumes the hooks, with a counter, so that nested
`DW_OP_entry_value` operations work.  PR 10 also restored upstream's name
`entry` for the `abbrev_entry` in the `DW_AT_import` case, which no longer
shadows a parameter.  It removed 10 of the 45 conflicts in the trial merge
of 2.47.

PR 14 replaced the 8 hooks in the `switch` of `decode_location_expression`
that harvest or record an operation, such as
`fjalar_harvest_plus_uconst (uvalue);`, with one hook after the `switch`,
`fjalar_harvest_location_op`, which dispatches on the operation.  2.47
changes the `printf` next to each of the 8 hooks, but no line next to the
new hook.  PR 14 also moved the first of `process_debug_info`'s two passes
over `.debug_info` from `display_debug_info` to
`fjalar_display_debug_section`, so `display_debug_info` is upstream's
again.  It removed 7 of the 26 conflicts in the trial merge of 2.47.  The
other hooks still cause 9 conflicts, because each hook is a line next to an
upstream change.

## Phase 4: `#if 0` blocks (evaluate by the trial-merge numbers)

Each `#if 0` block adds two boundary lines, which conflict when upstream edits
near them.  Much of the disabled code compiles unchanged with the shim.

PR 9 removed the 13 conflicts that `#if 0` boundaries caused in the trial
merge of 2.47:

- It removed the `#if 0` around 3 blocks in `readelf.c` and 8 in
  `dwarf.c`, including blocks that the conflicting blocks need, in order to
  compile or to free what they allocate.  The newly compiled code needed
  `N_` in the shim `sysdep.h`, `asprintf` in `my_libc.c`, and a pristine
  copy of Binutils' `include/opcode/riscv-opc.h`.  Fjalar never calls most
  of the newly compiled code.  The rest does not change Fjalar's output:
  `process_extended_line_op` decodes HP's extended line opcodes, which GCC
  and Clang do not emit; `read_and_display_attr_value` allocates the
  `loc_views` and `have_frame_base` arrays, which Fjalar does not read;
  and `free_debug_memory`, which Fjalar calls after it has harvested the
  debugging information, also frees `have_frame_base`, `cu_abbrev_map`,
  and `shndx_pool`, as upstream's does.  `free_debug_memory` does not free
  `loc_views`, so each compilation unit that has location lists leaks its
  `loc_views` array, as in upstream 2.39.  The merge of 2.47 fixes the
  leak, because 2.47's `free_debug_information` frees `loc_views`.  PR 9
  also restored upstream's writes to `loc_views`, which Fjalar had
  commented out.  The text segment of
  `fjalar-amd64-linux` grew by 32 KB, or 0.9%.
- It merged adjacent blocks in `readelf.c` whose code needs functions that
  Fjalar lacks, such as `gmtime`:  the block around `get_machine_name` with
  the block around the other architectures' `decode_*_machine_flags`, and
  the block around the other architectures' `process_*_specific` with the
  blocks around `process_gnu_liblist` and the note decoders.
- It moved 2 boundaries, so that they enclose only code that does not
  compile:  the end of the block around `parse_args` in `readelf.c`, and
  the start of the block in `free_debug_memory` in `dwarf.c`.

The other `#if 0` blocks cause no conflict in the trial merge of 2.47.  If
the trial merge of a later version shows that one does:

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
functions.  The calls of `read_and_display_attr_value` and
`decode_location_expression` in disabled code (in
`display_formatted_table`, `display_debug_lines_decoded`,
`display_debug_macro`, `display_loclists_list`, `display_loc_list_dwo`,
`display_offset_entry_loclists`, and `display_debug_names`), and upstream's
`display_debug_loc`, which calls some of them, compile unchanged since
PR 10.  A call in newly enabled code harvests nothing, because it runs
while `process_debug_info` is not reading the attributes of a DIE, or
without beginning a location expression.

## Phase 5: related improvements

- **Report to Binutils (optional; the user's choice).**  Some of Fjalar's
  changes fix upstream bugs, such as `%*s` -> `%.*s` in the `DW_MACINFO_*`
  output.  Each one that upstream accepts disappears from Fjalar's diff at
  the next merge.  Reporting them is outward-facing, so it is not part of the
  plan's required work.
- **Prevent regressions.**  PR 12 added `check-binutils-diff-size.sh`,
  which compares the table of Fjalar's changes that
  `./merge-binutils.sh --trial OLDVER` prints with the table in
  `binutils-diff-size.goal`, and a CI job, `binutils_diff_size`, that runs
  it.  A PR that changes the size of Fjalar's changes fails the job unless
  it also updates the goal file (with `--update`), so a reviewer sees the
  change in the PR's diff.  An upgrade updates the goal file too, because
  the goal file names the Binutils version.

## Phase 6: document the conventions

"Hints to modifying dwarf.c and readelf.c" in `doc/valgrind-merge.texinfo`
and `plan-upgrade-readelf.md` say not to edit a vendored file to fix a
warning, not to replace a libc call, and not to guard an output call.  The
hints also say to put new Fjalar code in a wrapper rather than in a
vendored file, and not to remove `static` from a function of a vendored
file.  PR 11 added the following conventions to those hints and to step 5
of `plan-upgrade-readelf.md`, and it listed every convention, including
these, in the comment at the top of the shim `sysdep.h`:

- A hook in a vendored file is a single line that calls a helper in the
  wrapper or in a Fjalar file.  `typedata.h` declares each helper that a
  wrapper defines, because `dwarf.h` has no include guard (see Phase 3).
- Do not add a parameter to a function of a vendored file.  Keep the state
  that Fjalar's hooks need in the wrapper, where hooks set and read it (see
  Phase 3).
- Prefer leaving upstream code compiled-but-unused to disabling it.

## Order and expected payoff

| PR | Content                             | Risk   | Estimate | Actual |
| -- | ----------------------------------- | ------ | -------: | -----: |
| 8  | Replaced functions, compact hooks   | medium |      200 |    573 |
| 9  | `#if 0` blocks                      | medium |        ? |     50 |
| 10 | Parameter threading                 | higher |       30 |     54 |
| 11 | Document the conventions            | low    |        0 |      0 |
| 12 | Check the diff size in CI           | low    |        0 |      0 |
| 13 | Warning fixes and cosmetic edits    | low    |        ? |     41 |
| 14 | One location-operation hook         | low    |        8 |      8 |

PRs 1 through 13 have landed.  "Estimate" is a rough estimate of the changed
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
| PR 6                |     263 |  1403 |     140 |        75 |
| PR 7                |     251 |  1055 |     133 |        69 |
| PR 8                |     230 |   495 |     120 |        58 |
| PR 9                |     205 |   445 |     120 |        45 |
| PR 10               |     191 |   412 |      99 |        35 |
| PR 13               |     179 |   389 |      81 |        26 |
| PR 14               |     171 |   381 |      81 |        19 |
