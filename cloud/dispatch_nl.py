import json, time, urllib.request
pods = json.load(open("pods5.json")); names = sorted(pods)
plan = {names[0]: ["NL 31", "NL 33"], names[1]: ["NL 32"], names[2]: ["NL 34"]}
def get(pod, path):
    try: return urllib.request.urlopen(urllib.request.Request(f"https://{pod}-8000.proxy.runpod.net/{path}?t={int(time.time())}", headers={"User-Agent": "curl/8.7.1"}), timeout=15).read().decode()
    except Exception: return None
t0 = time.time()
while time.time() - t0 < 900:
    if all(get(pods[n]["id"], "READY") is not None for n in names): break
    time.sleep(5)
for n, js in plan.items():
    body = f"PAR {len(js)}\nMAX 5400\n" + "\n".join(js) + "\n"
    req = urllib.request.Request(f"https://{pods[n]['id']}-8000.proxy.runpod.net/jobs", data=body.encode(), method="POST", headers={"User-Agent": "curl/8.7.1"})
    print(n, js, urllib.request.urlopen(req, timeout=30).read().decode().strip(), flush=True)
