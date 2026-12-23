set -eu

mkdir -p site/build
METALEAN_SOURCE_INDEX="$PWD/site/build/sources.json" lake lean site/Sources.lean
