#!/bin/bash
# RunPod pod: compile, serve /work/out on :8000 (GET) and accept the job list as POST, then run it with the requested parallelism.
mkdir -p /work/out && cd /work
nproc > out/NPROC_HOST; lscpu | grep -E "Model name" > out/CPUINFO 2>&1; free -g > out/MEM 2>&1; echo "${RUNPOD_POD_ID}" > out/PODID
python3 srv.py > out/srv.log 2>&1 &
cc -O3 -march=native -DMAXN=1700 -o forced64 forced64.c > out/build.log 2>&1 || echo BUILD_FAILED >> out/build.log
cc -O3 -march=native -DMAXN=3100 -o forced64r forced64r.c > out/build_r.log 2>&1 || echo BUILD_FAILED >> out/build.log
pip install -q python-sat > out/pip.log 2>&1; touch out/READY
until [ -f jobs.txt ]; do sleep 2; done
PAR=$(head -1 jobs.txt | awk '{print $2}'); MAX=$(head -2 jobs.txt | tail -1 | awk '{print $2}')
tail -n +3 jobs.txt > jobs_body.txt
date +%s > out/START; wc -l < jobs_body.txt > out/NJOBS; echo "$PAR $MAX" > out/PARMAX
timeout "$MAX" xargs -L1 -P "$PAR" bash runjob.sh < jobs_body.txt > out/xargs.log 2>&1
date +%s > out/END; touch out/ALL_DONE
sleep 1500; command -v runpodctl >/dev/null && runpodctl remove pod "$RUNPOD_POD_ID"
sleep 99999
