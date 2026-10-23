import json, sys, time, rp
N = int(sys.argv[1]); made = {}
for i in range(1, N + 1):
    n = f"r30-g{i}"; r = rp.create_gpu(n, "bundles/common.tgz")
    if r.get("id"):
        made[n] = {"id": r["id"], "vcpu": r.get("vcpuCount"), "cost": r.get("costPerHr"), "gpu": (r.get("machine") or {}).get("gpuTypeId")}; print(n, made[n], flush=True)
    else: print(n, "FAILED", str(r)[:160], flush=True)
json.dump(made, open("pods2.json", "w"), indent=1)
print("pods", len(made), "vCPU", sum(v["vcpu"] for v in made.values()), "cost/hr", round(sum(v["cost"] for v in made.values()), 2))
