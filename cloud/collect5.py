import json, time, urllib.request, os
pods = json.load(open("pods5.json")); os.makedirs("../results/cloud5", exist_ok=True)
def get(pod, path):
    try: return urllib.request.urlopen(urllib.request.Request(f"https://{pod}-8000.proxy.runpod.net/{path}?t={int(time.time())}", headers={"User-Agent": "curl/8.7.1"}), timeout=40).read().decode()
    except Exception: return None
while True:
    fin = 0
    for n, p in pods.items():
        t = get(p["id"], "results.txt")
        if t: open(f"../results/cloud5/{n}.txt", "w").write(t)
        fin += get(p["id"], "ALL_DONE") is not None
    print(time.strftime("%H:%M:%S"), "pods finished", fin, "/", len(pods), flush=True)
    if fin == len(pods): break
    time.sleep(120)
