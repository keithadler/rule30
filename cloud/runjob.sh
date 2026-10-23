#!/bin/bash
# one job per line of jobs.txt: KIND args...   (results are appended, prefixed by a tag, to out/results.txt)
cd /work; kind=$1; shift; tag="$kind $*"; tmp=$(mktemp)
case $kind in
  T)  # T w tr lo hi : tails; keep full lines only for periods other than 7, 14, 28; count all
      ./forced64 T $1 $2 1500 750 700 $3 $4 | awk '$2!=7&&$2!=14&&$2!=28{print "X",$1,$2} {c[$2]++} END{for(p in c)print "C",p,c[p]}' > $tmp ;;
  H)  ./forced64 H $1 $2 $3 $4 > $tmp ;;
  RS) timeout 3000 python3 reach2.py $1 $2 $3 $4 $5 $6 > $tmp 2>&1 ;;
  TS) timeout 1500 python3 travel_job.py $1 $2 $3 > $tmp 2>&1 ;;
  TP) timeout 1500 python3 travel_job2.py $1 $2 > $tmp 2>&1 ;;
  NL) [ -x ./nlfsr2 ] || cc -O3 -march=native -o nlfsr2 nlfsr2.c; python3 nlfsr2_check.py $1 $1 > $tmp 2>&1 ;;
  TR) ./forced64r T $1 $2 3000 1000 1500 $3 $4 | awk '$2!=7&&$2!=14&&$2!=28&&$2!=155&&$2!=728{print "X",$1,$2} {c[$2]++} END{for(p in c)print "C",p,c[p]}' > $tmp ;;
  GG) ./forced64r G $1 $2 $3 $4 > $tmp ;;
  ES) timeout 3000 python3 ether_sat.py $1 $1 $2 > $tmp 2>&1 ;;
esac
flock out/results.lock sh -c "sed 's/^/$tag | /' $tmp >> out/results.txt; echo done >> out/done.log"
rm -f $tmp
