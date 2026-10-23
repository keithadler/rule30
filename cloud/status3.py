import json, time, urllib.request, collections, sys
def get(pod, path):
    try: return urllib.request.urlopen(urllib.request.Request(f"https://{pod}-8000.proxy.runpod.net/{path}?t={int(time.time())}", headers={"User-Agent": "curl/8.7.1"}), timeout=20).read().decode()
    except Exception: return None
run = json.load(open("run3.json")); pods = run["ready"]; el = (time.time() - run["started"]) / 60
rate = sum(p["cost"] for p in pods.values()); seen = collections.defaultdict(set); fin = 0; tot = 0
for n, p in pods.items():
    t = get(p["id"], "results.txt") or ""; nj = int((get(p["id"], "NJOBS") or "0").strip() or 0); tot += nj
    for l in t.splitlines():
        if " | " in l: tag = l.split(" | ")[0]; seen[tag.split()[0] + (" " + tag.split()[1] if tag.split()[0] in "TH" else "")].add(tag)
    fin += get(p["id"], "ALL_DONE") is not None

done = sum(len(v) for v in seen.values())
print(f"elapsed {el:.0f} min | jobs finished {done}/{tot} ({100*done/max(tot,1):.0f}%) | pods fully done {fin}/{len(pods)} | spend so far ~${rate*el/60:.2f} (rate ${rate:.2f}/hr)")
import glob
found = []
for n, p in pods.items():
    for l in (get(p["id"], "results.txt") or "").splitlines():
        if "FOUND" in l: found.append(l.split(" | ")[1][:120])
print("FOUND backgrounds:", len(found)); [print("  ", f) for f in sorted(set(found))]
