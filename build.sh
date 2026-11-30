#!/bin/bash
set -e

echo "Building for $("$ISABELLE" getenv -b ISABELLE_IDENTIFIER) (* This should be Isabelle2025-2 *)"
ISABELLE="${ISABELLE:-isabelle}"
REPO="$(cd "$(dirname "$0")" && pwd)"
cd "$REPO"

rm -rf classes jarroot Isabelle_Refactor.jar
mkdir -p classes jarroot

"$ISABELLE" scalac -d classes src/isabelle/jedit/*.scala

cp -r classes/* jarroot/
cp actions.xml refactor.props plugin.props jarroot/

jar cf Isabelle_Refactor.jar -C jarroot .
cp Isabelle_Refactor.jar "$("$ISABELLE" getenv -b ISABELLE_HOME_USER)/jedit/jars/"

"$ISABELLE" components -u "$REPO"
