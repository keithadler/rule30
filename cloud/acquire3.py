"""Community-cloud pods only (cheap), until TARGET pods or SECS elapse."""
import json, sys, time, rp
TARGET, SECS = int(sys.argv[1]), int(sys.argv[2]); made = {}; t0 = time.time(); k = 0
while len(made) < TARGET and time.time() - t0 < SECS:
    got = False
    for mv in (24, 16, 8):
        k += 1; n = f"r30-u{k}"; r = rp.create_gpu(n, "bundles/common3.tgz", mv, "COMMUNITY")
        if r.get("id"):
            made[n] = {"id": r["id"], "vcpu": r.get("vcpuCount"), "cost": r.get("costPerHr"), "gpu": (r.get("machine") or {}).get("gpuTypeId")}
            print(n, made[n], flush=True); json.dump(made, open("pods4.json", "w"), indent=1); got = True; break
    if not got: time.sleep(5)
print("pods", len(made), "vCPU", sum(v["vcpu"] for v in made.values()), "cost/hr", round(sum(v["cost"] for v in made.values()), 2), flush=True)
