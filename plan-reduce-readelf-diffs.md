# Plan: reduce Fjalar's differences from Binutils' readelf code

Goal: make future Binutils upgrades (see `plan-upgrade-readelf.md`) cheaper by
shrinking Fjalar's diff against the pristine Binutils files.  Merge conflicts
happen where Fjalar's diff and upstream's diff touch nearby lines, so every
Fjalar-changed line that does not need to be in a vendored file is a future
conflict.

## Current state (against pristine 2.39)

Output of `./merge-binutils.sh --trial 2.47` on 2026-12-06, after PR 9:

| File        | Changes | Added | Removed | Conflicts |
| ----------- | ------: | ----: | ------: | --------: |
| `dwarf.c`   |     142 |   293 |     111 |        38 |
| `readelf.c` |      58 |   131 |       9 |         7 |
| `elfcomm.c` |       3 |    17 |       0 |         0 |
| `elfcomm.h` |       2 |     4 |       0 |         0 |
| total       |     205 |   445 |     120 |        45 |

"Changes" is the number of runs of consecutive changed lines.  "Conflicts"
is the number of conflicts in a merge of 2.47.

### Categories of changes

The remaining changed lines fall into these categories, roughly in
decreasing order of how cheaply they can be eliminated.

1. **Output changes, warning fixes, and cosmetic edits**: changes to what
   the files print (two `error` calls in `readelf.c` that print with
   `FJALAR_DPRINTF` instead, the commented-out "Unit Type" output in
   `process_debug_info`, `"("` instead of `"\t("` before a location
   expression, and a `printf (")\n")` added to `display_debug_frames`),
   real fixes (such as `%*s` -> `%.*s` in the `DW_MACINFO_*` output, which
   fixes an upstream bug that 2.47 still has), the `entry` -> `ab_entry`
   rename, and comment blocks that explain semantic changes (category 4).
   The rename avoids shadowing Fjalar's `entry` parameter (category 4).
2. **Fjalar code replacing upstream code**: Fjalar's versions of
   `display_debug_loc`, `display_debug_section`, and
   `process_section_contents` are in the wrappers.  What remains in the
   vendored files is the two `debug_displays` entries that name
   `fjalar_display_debug_loc`, and the `#if 0` around upstream's
   `display_debug_loc`, which calls functions that need the
   parameter-threading step of Phase 3 (see Phase 4).
3. **`#if 0` blocks**: 28 in `readelf.c` and 22 in `dwarf.c`, for code that
   Fjalar does not need, that targets other architectures, or that is
   guarded by a `do_*` flag that Fjalar never sets.  `elfcomm.c` and
   `elfcomm.h` each have one, around the archive code.
4. **Harvesting hooks and semantic changes**: each hook is a single line
   that calls a function in `typedata.c` or a `fjalar_*` function in a
   wrapper.  The rest is the `entry`/`pass2`/`ok_to_harvest`/`ll`
   parameters threaded through `decode_location_expression`,
   `read_and_display_attr_value`, and `read_and_display_attr`; DWARF 5
   restrictions; and location-list and location-view handling.  These are
   Fjalar's reason for existing, but their footprint can shrink.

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
must not be included before the vendored file includes it.  The remaining
step:

1. **Parameter threading** (category 4).  Replace the `entry`,
   `pass2`, `ok_to_harvest`, and `ll` parameters, which change the signatures
   of 3 functions and 10 compiled call sites, with file-scope state that
   `process_debug_info` and `display_loc_list` set.  4 of the call sites
   never harvest: the 3 in `display_debug_frames` pass
   `PASS_2, DO_NOT_HARVEST, 0, 0`, and the recursive call for
   `DW_OP_entry_value` passes `0, 0, 0, 0`.  That recursive call must not
   harvest, so it saves and restores the state.  Upstream's own code uses
   file-scope state this way.  This is the riskiest change in the plan.
   After PR 9, the signatures and call sites cause 9 of the 45 conflicts in
   the trial merge of 2.47:  the 3 signatures, the 3 calls in
   `display_debug_frames`, the recursive call in
   `read_and_display_attr_value`, the call in `read_and_display_attr`, and
   the call in `process_debug_info`.  Upstream changes each of them.  The
   hooks that use the parameters, such as
   `if (ok_to_harvest) fjalar_harvest_plus_uconst (entry, uvalue);`, cause
   8 more, which remain after this step, because each hook stays a line
   next to an upstream change.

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
`display_debug_loc`, which calls some of them, pass none of Fjalar's
arguments, so enabling one of them requires either adding the
arguments, which grows the diff, or doing the parameter-threading step of
Phase 3 first.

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
a warning, not to replace a libc call, and not to guard an output call.
The hints also say to put new Fjalar code in a wrapper rather than in a
vendored file, and not to remove `static` from a function of a vendored
file.  After Phase 3, add the remaining conventions to those hints and to
the comment at the top of the shim `sysdep.h`:

- A hook in a vendored file is a single line that calls a helper in the
  wrapper or in a Fjalar file.  `typedata.h` declares each helper that a
  wrapper defines, because `dwarf.h` has no include guard (see Phase 3).
- Prefer leaving upstream code compiled-but-unused to disabling it.

## Order and expected payoff

| PR | Content                             | Risk   | Estimate | Actual |
| -- | ----------------------------------- | ------ | -------: | -----: |
| 8  | Replaced functions, compact hooks   | medium |      200 |    573 |
| 9  | `#if 0` blocks                      | medium |        ? |     50 |
| 10 | Parameter threading                 | higher |       30 |        |

PRs 1 through 8 have landed.  "Estimate" is a rough estimate of the changed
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
