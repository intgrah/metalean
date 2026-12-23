set -eu

mkdir -p .lake/build
METALEAN_SOURCE_INDEX="$PWD/.lake/build/sources.json" lake lean site/Sources.lean
