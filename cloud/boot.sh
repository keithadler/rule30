#!/bin/bash
mkdir -p /work/out && cd /work
nproc > out/NPROC; lscpu | grep -E "Model name|^CPU\(s\)" > out/CPUINFO 2>&1; free -g > out/MEM 2>&1
cc -O3 -march=native -DMAXN=1700 -o forced64 forced64.c > out/build.log 2>&1 || echo BUILD_FAILED >> out/build.log
pip install -q python-sat > out/pip.log 2>&1
python3 -m http.server 8000 --directory /work/out > /dev/null 2>&1 &
date +%s > out/START; wc -l < jobs.txt > out/NJOBS
PAR=$(cat PAR 2>/dev/null || nproc)
timeout "${MAXSEC:-5400}" xargs -L1 -P "$PAR" bash runjob.sh < jobs.txt > out/xargs.log 2>&1
date +%s > out/END; touch out/ALL_DONE
sleep 1500; command -v runpodctl >/dev/null && runpodctl remove pod "$RUNPOD_POD_ID"
sleep 99999
