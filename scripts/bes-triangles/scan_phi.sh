#!/usr/bin/env bash
# scan all t-unbalanced cells with sizes in [t, MAX], 3 seeds each, 8 in parallel
t=$1; MAX=$2; ITERS=${3:-6000}
for x in $(seq $t $MAX); do for y in $(seq $t $MAX); do for z in $(seq $t $MAX); do
  mx=$(( x>y ? (x>z?x:z) : (y>z?y:z) )); mn=$(( x<y ? (x<z?x:z) : (y<z?y:z) ))
  [ $((mx-mn)) -ge $t ] || continue
  for s in 1 2 3; do echo "$t $x $y $z $s"; done
done; done; done | xargs -P 8 -n 5 sh -c './phi.py search $0 $1 $2 $3 --iters '"$ITERS"' --seed $4 $PHIFLAG | cut -c1-90'
