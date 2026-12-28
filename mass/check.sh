#!/bin/sh
# Run against an existing checkout of the official PrizeKit.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "${1:?Pass the path to Rule30PrizeKit}/lean"
pin=d21a0ec7e678d5018ce13e6acfb89831801dac7b
if [ "$(git rev-parse HEAD)" != "$pin" ]; then
  echo "Warning: tested against $pin, checking the supplied revision instead." >&2
fi
lake build Ruliology.CellularAutomata.Rule30ZeroCoastBridge Ruliology.CellularAutomata.Rule30PackedReconstruction
obj=$(mktemp -d)
trap 'rm -f "$obj/Leader.olean" "$obj/MassFrontier.olean"; rmdir "$obj"' EXIT
lake env lean -R "$here" -o "$obj/Leader.olean" "$here/Leader.lean"
lake env lean -R "$here" -o "$obj/MassFrontier.olean" "$here/MassFrontier.lean"
LEAN_PATH="$obj${LEAN_PATH:+:$LEAN_PATH}" lake env lean "$here/Rescue.lean"
LEAN_PATH="$obj${LEAN_PATH:+:$LEAN_PATH}" lake env lean "$here/Density.lean"
