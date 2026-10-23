import json, random, sys, time, urllib.request
import rp
def get(pod, path, tmo=15):
    try:
        req = urllib.request.Request(f"https://{pod}-8000.proxy.runpod.net/{path}", headers={"User-Agent": "curl/8.7.1"})
        with urllib.request.urlopen(req, timeout=tmo) as r: return r.read().decode()
    except Exception: return None
pods = json.load(open("pods4.json"))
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
jobs = [f"TP {P} {tau}" for P in range(8, 2001) for tau in (1, 2, 3, 4, 5, 6, 8)]
random.shuffle(jobs)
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
json.dump({"ready": ready, "started": time.time(), "max": MAX}, open("run4.json", "w"), indent=1)
print("dispatched. total jobs", len(jobs), "V", V)
