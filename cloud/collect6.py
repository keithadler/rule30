"""Every INTERVAL seconds pull results.txt from each pod in pods file $1 to results/cloud6/<pod>.txt, and print a one-line summary."""
import json, sys, time, urllib.request, os
pods = json.load(open(sys.argv[1])); interval = int(sys.argv[2]); os.makedirs("../results/cloud6", exist_ok=True)
def get(pod, path):
    try: return urllib.request.urlopen(urllib.request.Request(f"https://{pod}-8000.proxy.runpod.net/{path}?t={int(time.time())}", headers={"User-Agent": "curl/8.7.1"}), timeout=40).read().decode()
    except Exception: return None
while True:
    fin = 0; done = 0; alive = 0; found = set()
    for n, p in pods.items():
        t = get(p["id"], "results.txt")
        if t is not None:
            alive += 1; open(f"../results/cloud6/{n}.txt", "w").write(t)
            for l in t.splitlines():
                if " | done" in l: done += 1
                if "FOUND" in l: found.add(l.split(" | ", 1)[1][:110])
        fin += get(p["id"], "ALL_DONE") is not None
    print(time.strftime("%H:%M:%S"), f"pods answering {alive}/{len(pods)} | jobs done {done} | pods finished {fin} | FOUND {sorted(found)}", flush=True)
    if fin == len(pods): break
    time.sleep(interval)
