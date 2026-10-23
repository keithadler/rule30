"""Tiny RunPod REST helper. The API key is read from ~/Projects/ddsp-runpod/.env and never printed."""
import base64, json, os, sys, urllib.request
def key():
    for l in open(os.path.expanduser("~/Projects/ddsp-runpod/.env")):
        if l.startswith("RUNPOD_API_KEY="): return l.split("=", 1)[1].strip().strip("\"'")
def call(method, path, body=None):
    req = urllib.request.Request("https://rest.runpod.io/v1" + path, method=method, data=json.dumps(body).encode() if body is not None else None,
                                 headers={"Authorization": "Bearer " + key(), "Content-Type": "application/json", "User-Agent": "curl/8.7.1", "Accept": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=60) as r: t = r.read().decode(); return json.loads(t) if t else {}
    except urllib.error.HTTPError as e: return {"error": e.code, "body": e.read().decode()[:600]}
def create(name, vcpu, bundle_path, flavor="cpu5c", image="python:3.11", disk=20):
    b64 = base64.b64encode(open(bundle_path, "rb").read()).decode()
    return call("POST", "/pods", {"name": name, "computeType": "CPU", "cpuFlavorIds": flavor.split(","), "vcpuCount": vcpu, "imageName": image,
        "containerDiskInGb": disk, "volumeInGb": 0, "ports": ["8000/http"], "env": {"BUNDLE_B64": b64},
        "dockerStartCmd": ["bash", "-c", 'echo "$BUNDLE_B64" | base64 -d > /tmp/b.tgz && mkdir -p /work && cd /work && tar xzf /tmp/b.tgz && bash boot.sh']})
if __name__ == "__main__":
    a = sys.argv[1]
    if a == "create": print(json.dumps(create(sys.argv[2], int(sys.argv[3]), sys.argv[4], *(sys.argv[5:6] or ["cpu5c"])), indent=1)[:1500])
    elif a == "list": 
        r = call("GET", "/pods"); r = r if isinstance(r, list) else r
        for p in (r if isinstance(r, list) else []): print(p.get("id"), p.get("name"), p.get("desiredStatus"), p.get("costPerHr"), p.get("vcpuCount"))
        if not isinstance(r, list): print(r)
    elif a == "get": print(json.dumps(call("GET", "/pods/" + sys.argv[2]), indent=1)[:1500])
    elif a == "delete": print(call("DELETE", "/pods/" + sys.argv[2]))
    elif a == "killall":
        for p in call("GET", "/pods"):          # only pods this project created (names start with r30-); never touch other projects' pods
            if p.get("name", "").startswith("r30-"): print("delete", p["id"], p["name"], call("DELETE", "/pods/" + p["id"]))
GPU_TYPES = ["NVIDIA GeForce RTX 3090", "NVIDIA RTX A4000", "NVIDIA GeForce RTX 3090 Ti", "NVIDIA RTX A5000", "NVIDIA GeForce RTX 4090", "NVIDIA A40", "NVIDIA RTX A6000", "NVIDIA L40"]
def create_gpu(name, bundle_path, min_vcpu=24, cloud="COMMUNITY", min_ram=16):
    b64 = base64.b64encode(open(bundle_path, "rb").read()).decode()
    return call("POST", "/pods", {"name": name, "computeType": "GPU", "cloudType": cloud, "gpuTypeIds": GPU_TYPES, "gpuCount": 1,
        "minVCPUPerGPU": min_vcpu, "minRAMPerGPU": min_ram, "imageName": "python:3.11", "containerDiskInGb": 20, "volumeInGb": 0, "ports": ["8000/http"],
        "env": {"BUNDLE_B64": b64}, "dockerStartCmd": ["bash", "-c", 'echo "$BUNDLE_B64" | base64 -d > /tmp/b.tgz && mkdir -p /work && cd /work && tar xzf /tmp/b.tgz && bash boot2.sh']})
