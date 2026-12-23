set -eu

case "${1:-}" in
  ""|pdf) ;;
  *) echo 'Usage: sh site/build.sh [pdf]' >&2; exit 2 ;;
esac

export PATH="$PATH:$PWD/.lake/build/bin"
if [ "${1:-}" = pdf ]; then
  (cd site && forester build --emit-xml)
fi
(cd site && forester build)
app="$(dirname "$(dirname "$(command -v forester)")")/share/forester/themes/default/min.js"
if [ ! -f "$app" ]; then
  app=site/build/forester/min.js
  mkdir -p site/build/forester
  if [ ! -f "$app" ]; then
    curl -fsSL --remove-on-error https://www.forester-notes.org/min.js -o "$app"
  fi
  echo "2ae4cab1a66388784ebb3b05799ca97ec91116dfe0c050979898f21764059fa6  $app" | sha256sum -c -
fi
mkdir -p site/build/html
cp "$app" site/build/html/min.js
index=site/build/sources.json
if [ ! -f "$index" ] || [ -n "${GITHUB_ACTIONS:-}" ]; then
  sh site/index.sh
else
  newer=$(find Metalean Metalean.lean site/Sources.lean lean-toolchain -newer "$index" -print -quit)
  if [ -n "$newer" ]; then
    sh site/index.sh
  fi
fi
npm --prefix site ci --cache "$PWD/site/build/npm" --no-audit --no-fund --ignore-scripts
site/node_modules/.bin/tsc -p site
node site/build/render/build.js "$@"
if [ "${1:-}" = pdf ]; then
  cd site/build/latex
  latexmk -lualatex -halt-on-error -interaction=nonstopmode metalean.tex
fi
