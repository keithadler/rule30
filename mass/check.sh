#!/bin/sh
# Run against an existing checkout of the official PrizeKit.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "${1:?Pass the path to Rule30PrizeKit}/lean"
pin=d21a0ec7e678d5018ce13e6acfb89831801dac7b
if [ "$(git rev-parse HEAD)" != "$pin" ]; then
  echo "Warning: tested against $pin, checking the supplied revision instead." >&2
fi
lake build Ruliology.CellularAutomata.Rule30ZeroCoastBridge Ruliology.CellularAutomata.Rule30PackedReconstruction Ruliology.CellularAutomata.Rule30ConeTip
obj=$(mktemp -d)
trap 'rm -f "$obj/Leader.olean" "$obj/MassFrontier.olean" "$obj/Rescue.olean" "$obj/Plateau.olean" "$obj/EarlyExit.olean" "$obj/Exact.olean" "$obj/Drop.olean" "$obj/ForcedGrowth.olean" "$obj/TwoBits.olean" "$obj/RepairTransfer.olean" "$obj/Parity.olean" "$obj/Returns.olean" "$obj/Adjacent.olean" "$obj/SwitchRepair.olean"; rmdir "$obj"' EXIT
export LEAN_PATH="$obj${LEAN_PATH:+:$LEAN_PATH}"
for name in Leader MassFrontier Rescue Plateau EarlyExit Exact Drop ForcedGrowth TwoBits RepairTransfer Parity Returns Adjacent SwitchRepair; do
  lake env lean -R "$here" -o "$obj/$name.olean" "$here/$name.lean"
done
for name in Density Examples; do
  lake env lean "$here/$name.lean"
done
