#!/usr/bin/env bash
# Build one independent set of proofs. Only hand off the requested modules,
# so the final job can check the rest of the dependency graph with Lake.
set -euo pipefail
part=${1:?expected a certificate group}
out=${2:?expected an output directory}

targets=()
case "$part" in
  cases-[1-4])
    # Interleave the ring sizes to balance the four jobs.
    for ((i=${part#cases-}; i<=633; i+=4)); do
      printf -v suffix 'Cf%03d' "$i"
      targets+=("FourColor.Reducibility.$suffix")
    done
    # Transfer the shared ring tables once. In particular, rebuilding Nets14
    # in the verification job would repeat the slowest prerequisite.
    if [[ $part == cases-1 ]]; then
      targets+=(FourColor.Reducibility.Nets{6..14})
    fi
    ;;
  faces-5-8) targets=(FourColor.Present.P{5..8}.Exclude) ;;
  faces-9-11) targets=(FourColor.Present.P{9..11}.Exclude) ;;
  *) echo "Unknown certificate group: $part" >&2; exit 2 ;;
esac

lake build --wfail "${targets[@]}"
files=()
for target in "${targets[@]}"; do
  stem=${target//.//}
  test -s ".lake/build/lib/lean/$stem.olean"
  test -s ".lake/build/lib/lean/$stem.trace"
  if [[ $target == *.Exclude ]]; then
    # Include every subtree imported by this exclusion.
    files+=(.lake/build/{lib/lean,ir}/"${stem%/*}")
  else
    files+=(.lake/build/{lib/lean,ir}/"$stem".*)
  fi
done

mkdir -p "$out"
tar --zstd --exclude='*.setup.json' -cf "$out/$part.tar.zst" "${files[@]}"
