#!/bin/bash
# Usage: ./run.sh <folder> <Module> <Config>     e.g. ./run.sh scheduler Scheduler CalibrateSTW
# Needs Java 11+. Downloads TLC on first use.
set -e
root="$(cd "$(dirname "$0")" && pwd)"
jar="${TLA_JAR:-$root/tla2tools.jar}"
[ -f "$jar" ] || curl -fsSL -o "$jar" https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar
cd "$root/$1"
exec java ${TLC_HEAP:+-Xmx$TLC_HEAP} -XX:+UseParallelGC -cp "$jar" tlc2.TLC -noGenerateSpecTE -lncheck final \
  -workers "${TLC_WORKERS:-auto}" -metadir "$(mktemp -d)" -config "$3.cfg" "$2.tla"
