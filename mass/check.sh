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
trap 'rm -f "$obj/Leader.olean" "$obj/MassFrontier.olean" "$obj/Rescue.olean" "$obj/Plateau.olean" "$obj/EarlyExit.olean" "$obj/Exact.olean" "$obj/Drop.olean"; rmdir "$obj"' EXIT
export LEAN_PATH="$obj${LEAN_PATH:+:$LEAN_PATH}"
for name in Leader MassFrontier Rescue Plateau EarlyExit Exact Drop; do
  lake env lean -R "$here" -o "$obj/$name.olean" "$here/$name.lean"
done
for name in Density Examples; do
  lake env lean "$here/$name.lean"
done
