import json, sys, time, rp
fl = "cpu3c,cpu5c,cpu3g,cpu5g,cpu3m,cpu5m"
names = [f"r30-c{i}" for i in range(1, 17)] + ["r30-sat"]
made = {}
for n in names:
    for vc in ((16, 8, 4) if n != "r30-sat" else (16, 8, 4)):
        r = rp.create(n, vc, f"bundles/{n}.tgz", fl)
        if r.get("id"):
            made[n] = (r["id"], vc, r.get("costPerHr"), r.get("cpuFlavorId")); print(n, made[n], flush=True); break
    else: print(n, "NO CAPACITY", flush=True)
json.dump(made, open("pods.json", "w"))
print("pods:", len(made), "vCPU:", sum(v[1] for v in made.values()), "cost/hr:", round(sum(v[2] for v in made.values()), 2))
