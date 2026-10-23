import json, random, sys, time, urllib.request
import rp
def get(pod, path, tmo=15):
    try:
        req = urllib.request.Request(f"https://{pod}-8000.proxy.runpod.net/{path}", headers={"User-Agent": "curl/8.7.1"})
        with urllib.request.urlopen(req, timeout=tmo) as r: return r.read().decode()
    except Exception: return None
pods = json.load(open("pods6.json"))
print("waiting for pods to compile and report READY ...", flush=True)
ready = {}
t0 = time.time()
while len(ready) < len(pods) and time.time() - t0 < 900:
    for n, p in pods.items():
        if n not in ready and get(p["id"], "READY") is not None and "BUILD_FAILED" not in (get(p["id"], "build.log") or ""): ready[n] = p
    time.sleep(5)
print("ready:", len(ready), "of", len(pods), flush=True)
V = sum(p["vcpu"] for p in ready.values())
random.seed(30)
jobs = []
for w in range(27, 31):                       # tails: rolling-memory scan, N=3000, periods up to 1500
    for tr in (2, 3):
        for lo in range(0, 1 << w, 1 << 20): jobs.append(f"TR {w} {tr} {lo} {min(1 << w, lo + (1 << 20))}")
for r in range(28, 35):                       # gap statistics beyond the seed edge
    for tr in (2, 3):
        for lo in range(0, 1 << r, 1 << 26): jobs.append(f"GG {r} {tr} {lo} {min(1 << r, lo + (1 << 26))}")
order = ["TR 27", "GG 28", "GG 29", "TR 28", "GG 30", "GG 31", "TR 29", "GG 32", "GG 33", "TR 30", "GG 34"]
def rank(j):
    f = j.split(); k = f[0] + " " + f[1]; return order.index(k)
random.shuffle(jobs); jobs.sort(key=rank)
MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5400
slot = 0
for n, p in ready.items():
    mine = set(range(slot, slot + p["vcpu"])); slot += p["vcpu"]
    body = f"PAR {p['vcpu']}\nMAX {MAX}\n" + "\n".join(j for i, j in enumerate(jobs) if (i % V) in mine) + "\n"
    req = urllib.request.Request(f"https://{p['id']}-8000.proxy.runpod.net/jobs", data=body.encode(), method="POST", headers={"User-Agent": "curl/8.7.1"})
    ok = None
    for _ in range(5):
        try: ok = urllib.request.urlopen(req, timeout=30).read().decode().strip(); break
        except Exception as e: ok = str(e); time.sleep(3)
    print(n, p["id"], p["vcpu"], "vCPU", body.count("\n") - 2, "jobs ->", ok, flush=True)
json.dump({"ready": ready, "started": time.time(), "max": MAX}, open("run6.json", "w"), indent=1)
print("dispatched. total jobs", len(jobs), "V", V)
