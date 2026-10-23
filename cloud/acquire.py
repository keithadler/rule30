"""Keep trying to get GPU-class pods (we only want their vCPUs) until TARGET pods exist or the time budget runs out."""
import json, sys, time, rp
TARGET, SECS = int(sys.argv[1]), int(sys.argv[2])
made = json.load(open("pods2.json")); t0 = time.time(); k = len(made)
variants = [(24, "COMMUNITY"), (16, "COMMUNITY"), (8, "COMMUNITY"), (16, "SECURE"), (8, "SECURE")]
while len(made) < TARGET and time.time() - t0 < SECS:
    got = False
    for mv, cloud in variants:
        k += 1; n = f"r30-g{k}"; r = rp.create_gpu(n, "bundles/common.tgz", mv, cloud)
        if r.get("id"):
            made[n] = {"id": r["id"], "vcpu": r.get("vcpuCount"), "cost": r.get("costPerHr"), "gpu": (r.get("machine") or {}).get("gpuTypeId"), "cloud": cloud}
            print(n, made[n], flush=True); json.dump(made, open("pods2.json", "w"), indent=1); got = True; break
    if not got: time.sleep(6)
print("pods", len(made), "vCPU", sum(v["vcpu"] for v in made.values()), "cost/hr", round(sum(v["cost"] for v in made.values()), 2), flush=True)
