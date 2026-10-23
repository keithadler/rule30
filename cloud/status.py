import json, time, urllib.request, collections, sys
def get(pod, path):
    try: return urllib.request.urlopen(urllib.request.Request(f"https://{pod}-8000.proxy.runpod.net/{path}?t={int(time.time())}", headers={"User-Agent": "curl/8.7.1"}), timeout=20).read().decode()
    except Exception: return None
run = json.load(open("run.json")); pods = run["ready"]; el = (time.time() - run["started"]) / 60
rate = sum(p["cost"] for p in pods.values()); seen = collections.defaultdict(set); fin = 0; tot = 0
for n, p in pods.items():
    t = get(p["id"], "results.txt") or ""; nj = int((get(p["id"], "NJOBS") or "0").strip() or 0); tot += nj
    for l in t.splitlines():
        if " | " in l: tag = l.split(" | ")[0]; seen[tag.split()[0] + (" " + tag.split()[1] if tag.split()[0] in "TH" else "")].add(tag)
    fin += get(p["id"], "ALL_DONE") is not None
exp = {}
for w in range(27, 32): exp[f"T {w}"] = 2 * (1 << w) // (1 << 21)
for r in range(33, 38): exp[f"H {r}"] = 2 * (1 << r) // (1 << 27)
exp["ES"] = 120; exp["RS"] = 6
done = sum(len(v) for v in seen.values())
print(f"elapsed {el:.0f} min | jobs finished {done}/{tot} ({100*done/max(tot,1):.0f}%) | pods fully done {fin}/{len(pods)} | spend so far ~${rate*el/60:.2f} (rate ${rate:.2f}/hr)")
for k in ["ES", "RS"] + [f"T {w}" for w in range(27, 32)] + [f"H {r}" for r in range(33, 38)]:
    print(f"  {k:6} {len(seen.get(k, ())):>5}/{exp[k]}")
