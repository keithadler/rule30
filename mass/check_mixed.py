"""Reproduce generated mixed-history certificates and the three 84-bit tile inputs."""
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
for generator, module in [
    ("first_ten", "FirstTenBand"), ("ten_cases", "TenCases"), ("ten_suffix", "TenSuffix"),
    ("second_band", "SecondBand"), ("paired", "PairedSuffix"),
    ("third_band", "ThirdBand"), ("fifth_band", "FifthBand"),
    ("marker_band", "MarkerBand"), ("six_merge", "SixRows")
]:
    data = subprocess.check_output([sys.executable, str(here / f"gen_{generator}.py")], cwd=here)
    if data != (here / (module + ".lean")).read_bytes():
        raise SystemExit(f"Certificate mismatch in {module}.lean")
    print("Reproduced", module)

def inverse(gaps, width):
    """Recover seed bits from wall observations by computing successive columns."""
    trace = "".join("0" + "1" * (d-1) for d in gaps) + "011111" * (width//6+1)
    a, b, y = int(trace[:width][::-1], 2), 0, 0
    for i in range(width):
        y |= (a & 1) << i
        b, a = a, (a >> 1) ^ (a | b)
    return y

for module, suffix, length in [
    ("TenTiles", [], 2186), ("PairedTiles", [10], 2428), ("PairedTiles", [6, 10], 2422)
]:
    y = inverse([6]*26 + [10] + suffix, length+84)
    seed, tile = y % (1 << length), y >> length
    contents = (here / (module + ".lean")).read_text()
    for value in (seed, tile):
        if not re.search(rf"\b{value}\b", contents):
            raise SystemExit(f"Tile mismatch in {module}.lean at {length}")
    print("Recovered", length, "leading inverse steps and tile", tile)
