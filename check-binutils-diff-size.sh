#!/bin/bash

# This script checks that the size of Fjalar's changes to its copies of
# Binutils files is the size that binutils-diff-size.goal records.  Each
# changed line in those files can conflict with upstream's changes at the
# next upgrade (see chapter "Updating Readelf from Binutils" of
# doc/valgrind-merge.texinfo), so a pull request that changes the size must
# also change the goal file, where a reviewer notices the change.
#
# Usage: ./check-binutils-diff-size.sh [--update]
#   --update  Write the size to binutils-diff-size.goal instead of comparing
#             the size with it.
#
# The size is the table that "./merge-binutils.sh --trial OLDVER" prints,
# where OLDVER is BINUTILS_VERSION in valgrind/REVISION:  for each file that
# Fjalar changed, the number of changes (runs of consecutive changed lines),
# added lines, and removed lines.  Like merge-binutils.sh, the script
# measures the files in the work tree, including uncommitted changes to
# tracked files, and it downloads Binutils OLDVER into /tmp/$USER/binutils
# unless an earlier run did.
#
# Exit status: 0 if the size equals the goal, or with --update, 1 if the size
# differs from the goal, 2 on error.

set -e
set -o pipefail
# Make a failure inside a command substitution stop the script.
shopt -s inherit_errexit
# Exit with status 2, because status 1 means that the size differs.
trap 'echo "$0: command failed at line $LINENO" >&2; exit 2' ERR

update=false
if [ "${1-}" = --update ]; then
  update=true
  shift
fi
if [ $# -ne 0 ]; then
  echo "Usage: $0 [--update]" >&2
  exit 2
fi

# The Fjalar tree that contains this script, even if $0 is a symbolic link.
FJALARDIR=$(dirname -- "$(readlink -f -- "$0")")
source "$FJALARDIR/binutils-common.sh"
goal=$FJALARDIR/binutils-diff-size.goal

version=$(fjalar_binutils_version)
# The output starts with an empty line, which the goal file omits.
size=$("$FJALARDIR/merge-binutils.sh" --trial "$version" | sed '1{/^$/d}')

if [ "$update" = true ]; then
  printf '%s\n' "$size" > "$goal"
  echo "Wrote $goal:"
  cat "$goal"
  exit 0
fi

if [ ! -f "$goal" ]; then
  echo "$0: $goal does not exist.  Create it by running" >&2
  echo "  $0 --update" >&2
  exit 2
fi
# diff exits with status 1 if the files differ, and 2 on error.
status=0
diff -u --label "$goal" --label "the work tree's size" "$goal" - <<< "$size" || status=$?
if [ "$status" -gt 1 ]; then
  echo "$0: diff failed to compare the size with $goal" >&2
  exit 2
fi
if [ "$status" -eq 1 ]; then
  echo
  echo "The size of Fjalar's changes to its copies of Binutils files differs"
  echo "from the size that $goal records."
  echo "A change that adds changed lines to a Binutils-derived file makes every"
  echo "future upgrade of Binutils harder; avoid it if you can, as described in"
  echo "\"Hints to modifying dwarf.c and readelf.c\" in doc/valgrind-merge.texinfo."
  echo "If the change is intended, update the goal file by running"
  echo "  $0 --update"
  echo "and commit it, so that a reviewer sees the change in size."
  exit 1
fi
