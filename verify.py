#!/usr/bin/env python3
"""Exact independent checks using only Python 3.9+ and the standard library.

Run without flags to reproduce both tables and the finite sweep.
Vertices here use the paper's one-based numbering.
"""
from collections import deque
from itertools import combinations
from math import inf

def require(test, message):
    if not test:
        raise ValueError(message)

def graph(n, t):
    a = {v: set() for v in range(1, n+1)}
    for u, v in combinations(a, 2):
        if v-u in (1, t):
            a[u].add(v)
            a[v].add(u)
    return a

def bfs(g, start):
    queue = deque([start])
    d = {start: 0}
    while queue:
        u = queue.popleft()
        for v in g[u]:
            if v not in d:
                d[v] = d[u] + 1
                queue.append(v)
    require(len(d) == len(g), "Disconnected graph")
    return d

def show(n,t):
    require(t%2==1 and t>=5 and n>=t+2, "Theorem 9 hypotheses")
    g = graph(n,t)
    d = {v: bfs(g,v) for v in g}
    # Cross-check each ordered pair via repeated relaxation of a distance matrix.
    f = [[0 if x==y else 1 if abs(x-y) in (1,t) else inf
          for y in range(n)] for x in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                f[i][j] = min(f[i][j], f[i][k]+f[k][j])
    require(all(f[x-1][y-1] == d[x][y] for x in g for y in g), "Distance mismatch")
    def resolves(S):
        return len({tuple(d[l][x] for l in S) for x in g}) == n
    require(not any(resolves((v,)) for v in g), "Singleton resolves")
    pairs = [S for S in combinations(g,2) if resolves(S)]
    a, b = 1,n-t+1
    require((a,b) in pairs, "Pair failed")
    print(f"T_{n}(1,{t}) | edges = {sum(map(len,g.values()))//2} | dimension = 2")
    print("All resolving pairs:", pairs)
    print("v     d(v,1)   d(v,%d)" % b)
    for v in g:
        print(f"{v:2}    {d[a][v]:3}      {d[b][v]:3}")
    print()

def sweep(limit):
    tests = 0
    for t in range(7,limit+1,2):
        for s in range(2,(t-3)//2+1):
            n = t+s
            g = graph(n,t)
            a,b = bfs(g,1),bfs(g,s+1)
            require(len({(a[v],b[v]) for v in g})==n, (n,t))
            require(min(map(len,g.values())) >= 2, (n,t))
            tests += 1
    print(f"Verified {tests} odd-t family members with t <= {limit}.")

if __name__ == '__main__':
    show(12,9)
    show(9,7)
    sweep(101)
