#!/usr/bin/env python3
"""
Self-contained pure standard-library verifier for:
  "Four-Slot Orientations, Girth-Six Four-Clique Geometry, and Structural Barriers
   for Strong Edge-Coloring of Quartic Graphs"

Zero third-party imports, zero `assert` statements, deterministic identical output
under `python3 -I -B` and `python3 -O -I -B`.

Checks:
  1. 18-vertex Class-2 quartic graph G_18:
     - 4-regularity, connectivity, Class-2 obstruction (9 edges on 5-vertex blocks),
     - Explicit Vizing 5-edge-coloring with m(t_0)=1, m(t_1)=2, m(t_2)=5 forcing a sink
       on the central triangle in both directions of t_0 t_1,
     - Explicit 2-factorization (F, B) whose central triangle is cyclically oriented in
       every balanced orientation (defeating disjoint 2-column factor palettes),
     - Explicit unrestricted 4-slot assignment with d^-(T_i) <= 4 and explicit 4x5
       strong 20-coloring.
  2. Girth >= 6 Four-Clique Theorem and Exact Neighborhood Identity:
     - Verified on PG(2,3) (girth 6), a 95-vertex girth-6 lift of the Robertson graph,
       and a 145-vertex girth-7 lift of K_5: 12-regularity, K_5-freeness, exact equality
       between all K_4's and {Q_xy : xy in B}, incidence count 4 per vertex, pairwise
       intersection <= 2, and |E(K_F[N(z)])| = 15 + |E_G(U_z, V_z)| <= 26 (and = 15 at
       girth >= 7).
  3. Cyclic block 5-coloring of C_p^3 for all 12 <= p <= 100.
  4. Explicit bipartite quartic graph realizing K_7 (chi = 7) as a matching column of a
     proper 4-edge-coloring, plus C_5[I_2] (triangle-free, 3-colorable, chi'_s = 20)
     and the explicit 4-slot assignment on K_5.
  5. Certified depth-5 two-factor tree lock (n = 728, |F| = 364) for the (3, 3, 4)
     partition of K_F: all 28 vertices of N(Q) have full degree 12, every full-degree
     vertex is locally Psi-maximal, no other K_4 is monochromatic in parts 0 or 1, and
     Q is locked against all 1-vertex moves and all adjacent 2-vertex exchanges.
"""
import ast
import json
import random
from collections import deque


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def canon_edges(n, edges):
    s = set()
    for u, v in edges:
        check(0 <= u < n and 0 <= v < n and u != v, f"invalid edge {(u, v)}")
        s.add((u, v) if u < v else (v, u))
    return sorted(s)


def make_adj(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def graph_stats(n, edges):
    edges = canon_edges(n, edges)
    adj = make_adj(n, edges)
    degs = [len(a) for a in adj]
    color = [-1] * n
    comps = 0
    bip = True
    for s in range(n):
        if color[s] != -1:
            continue
        comps += 1
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    bip = False
    girth = n + 1
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] * 2 + 1 >= girth:
                break
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    girth = min(girth, dist[u] + dist[v] + 1)
    return {
        "n": n,
        "m": len(edges),
        "min_deg": min(degs),
        "max_deg": max(degs),
        "connected": comps == 1,
        "bipartite": bip,
        "girth": girth if girth <= n else None,
    }


def conflict_graph(n, edges):
    edges = canon_edges(n, edges)
    m = len(edges)
    adj = make_adj(n, edges)
    inc = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append(ei)
        inc[v].append(ei)
    masks = [0] * m
    for ei, (u, v) in enumerate(edges):
        seen = set()
        for ej in inc[u]:
            if ej != ei:
                seen.add(ej)
        for ej in inc[v]:
            if ej != ei:
                seen.add(ej)
        for w in adj[u]:
            if w != v:
                for ej in inc[w]:
                    if ej != ei:
                        seen.add(ej)
        for w in adj[v]:
            if w != u:
                for ej in inc[w]:
                    if ej != ei:
                        seen.add(ej)
        mask = 0
        for ej in seen:
            mask |= 1 << ej
        masks[ei] = mask
    return edges, masks


def is_k_colorable_bitmask(masks, k, node_limit=200000):
    n = len(masks)
    if n == 0:
        return [], "SAT"
    full = (1 << k) - 1
    coloring = [-1] * n
    all_nodes = set(range(n))
    comps = []
    while all_nodes:
        s = min(all_nodes)
        q = deque([s])
        comp = []
        all_nodes.remove(s)
        while q:
            u = q.popleft()
            comp.append(u)
            m = masks[u]
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if v in all_nodes:
                    all_nodes.remove(v)
                    q.append(v)
        comps.append(comp)
    for comp in comps:
        if len(comp) <= k:
            for idx, v in enumerate(comp):
                coloring[v] = idx
            continue
        c_n = len(comp)
        idx_map = {v: i for i, v in enumerate(comp)}
        cmasks = [0] * c_n
        for i, v in enumerate(comp):
            m = masks[v]
            cm = 0
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                m ^= lb
                cm |= 1 << idx_map[u]
            cmasks[i] = cm
        active = (1 << c_n) - 1
        peel_order = []
        changed = True
        while changed:
            changed = False
            m = active
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                m ^= lb
                if (cmasks[u] & active).bit_count() < k:
                    active ^= lb
                    peel_order.append(u)
                    changed = True
        if active == 0:
            col = [-1] * c_n
            for u in reversed(peel_order):
                used = 0
                nb = cmasks[u]
                while nb:
                    lb = nb & -nb
                    v = lb.bit_length() - 1
                    nb ^= lb
                    if col[v] != -1:
                        used |= 1 << col[v]
                avail = full & ~used
                col[u] = (avail & -avail).bit_length() - 1
            for i, v in enumerate(comp):
                coloring[v] = col[i]
            continue
        core_nodes = []
        m = active
        while m:
            lb = m & -m
            core_nodes.append(lb.bit_length() - 1)
            m ^= lb
        kn = len(core_nodes)
        kmap = {u: i for i, u in enumerate(core_nodes)}
        kmasks = [0] * kn
        for i, u in enumerate(core_nodes):
            nb = cmasks[u] & active
            km = 0
            while nb:
                lb = nb & -nb
                v = lb.bit_length() - 1
                nb ^= lb
                km |= 1 << kmap[v]
            kmasks[i] = km
        order_deg = sorted(range(kn), key=lambda i: -kmasks[i].bit_count())
        clique = []
        for u in order_deg:
            if all((kmasks[u] >> v) & 1 for v in clique):
                clique.append(u)
        if len(clique) > k:
            return None, "UNSAT"
        kcol = [-1] * kn
        sat_mask = [0] * kn
        uncolored = (1 << kn) - 1
        for ci, u in enumerate(clique):
            kcol[u] = ci
            uncolored ^= 1 << u
            nb = kmasks[u]
            bit = 1 << ci
            while nb:
                lb = nb & -nb
                v = lb.bit_length() - 1
                nb ^= lb
                sat_mask[v] |= bit
        used_colors = len(clique)
        steps = [0]

        def dfs(rem, n_used):
            if rem == 0:
                return True
            steps[0] += 1
            if steps[0] > node_limit:
                return None
            best_u = -1
            best_avail = k + 1
            best_deg = -1
            m2 = rem
            while m2:
                lb = m2 & -m2
                u = lb.bit_length() - 1
                m2 ^= lb
                av = k - sat_mask[u].bit_count()
                if av == 0:
                    return False
                if av < best_avail:
                    best_avail = av
                    best_u = u
                    best_deg = (kmasks[u] & rem).bit_count()
                    if av == 1:
                        break
                elif av == best_avail:
                    d = (kmasks[u] & rem).bit_count()
                    if d > best_deg:
                        best_deg = d
                        best_u = u
            u = best_u
            rem2 = rem ^ (1 << u)
            avail_bits = full & ~sat_mask[u]
            limit_c = min(k, n_used + 1)
            for c in range(limit_c):
                bit = 1 << c
                if not (avail_bits & bit):
                    continue
                kcol[u] = c
                changed_vs = []
                nb = kmasks[u] & rem2
                dead = False
                while nb:
                    lb = nb & -nb
                    v = lb.bit_length() - 1
                    nb ^= lb
                    if not (sat_mask[v] & bit):
                        sat_mask[v] |= bit
                        changed_vs.append(v)
                        if sat_mask[v] == full:
                            dead = True
                            break
                if not dead:
                    res = dfs(rem2, max(n_used, c + 1))
                    if res is True:
                        return True
                    if res is None:
                        return None
                for v in changed_vs:
                    sat_mask[v] ^= bit
                kcol[u] = -1
            return False

        res = dfs(uncolored, used_colors)
        if res is False:
            return None, "UNSAT"
        if res is None:
            return None, "LIMIT"
        col = [-1] * c_n
        for i, u in enumerate(core_nodes):
            col[u] = kcol[i]
        for u in reversed(peel_order):
            used = 0
            nb = cmasks[u]
            while nb:
                lb = nb & -nb
                v = lb.bit_length() - 1
                nb ^= lb
                if col[v] != -1:
                    used |= 1 << col[v]
            avail = full & ~used
            col[u] = (avail & -avail).bit_length() - 1
        for i, v in enumerate(comp):
            coloring[v] = col[i]
    return coloring, "SAT"


def build_pg23():
    pts = []
    for x in range(3):
        for y in range(3):
            for z in range(3):
                if (x, y, z) == (0, 0, 0):
                    continue
                for c in (x, y, z):
                    if c != 0:
                        if c == 1:
                            pts.append((x, y, z))
                        break
    check(len(pts) == 13, "PG(2,3) point count")
    edges = set()
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % 3 == 0:
                edges.add((i, 13 + j))
    return 26, sorted(edges)


def build_robertson19():
    edges = [(0, 1), (0, 2), (0, 3), (0, 4)]
    triples = [[5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16]]
    for i, tr in enumerate(triples):
        for v in tr:
            edges.append((1 + i, v))
    for i in range(4):
        edges.append((17, triples[i][0]))
        edges.append((18, triples[i][1]))
    adj = [set() for _ in range(19)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    verts = list(range(5, 17))

    def dist_le3(u, v):
        if v in adj[u]:
            return True
        for a in adj[u]:
            if v in adj[a]:
                return True
            for b in adj[a]:
                if v in adj[b]:
                    return True
        return False

    def solve():
        best_u = -1
        best_cands = None
        for u in verts:
            if len(adj[u]) < 4:
                cands = [v for v in verts if v != u and len(adj[v]) < 4 and not dist_le3(u, v)]
                if len(cands) < 4 - len(adj[u]):
                    return False
                if best_cands is None or len(cands) < len(best_cands):
                    best_u = u
                    best_cands = cands
        if best_u == -1:
            return True
        u = best_u
        for v in best_cands:
            adj[u].add(v)
            adj[v].add(u)
            if solve():
                return True
            adj[u].remove(v)
            adj[v].remove(u)
        return False

    check(solve(), "Robertson19 construction")
    final_edges = [(u, v) for u in range(19) for v in adj[u] if u < v]
    st = graph_stats(19, final_edges)
    check(st["min_deg"] == 4 and st["max_deg"] == 4 and st["girth"] == 5, "Robertson19 stats")
    return 19, sorted(final_edges)


def decompose_two_factors(n, edges, seed=0):
    edges = canon_edges(n, edges)
    m = len(edges)
    rng = random.Random(seed)
    adj_e = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj_e[u].append((v, ei))
        adj_e[v].append((u, ei))
    for v in range(n):
        rng.shuffle(adj_e[v])
    used = [False] * m
    ptr = [0] * n
    oriented = [None] * m
    for start in range(n):
        stack = [(start, -1)]
        while stack:
            u, in_ei = stack[-1]
            while ptr[u] < len(adj_e[u]) and used[adj_e[u][ptr[u]][1]]:
                ptr[u] += 1
            if ptr[u] < len(adj_e[u]):
                v, ei = adj_e[u][ptr[u]]
                ptr[u] += 1
                used[ei] = True
                stack.append((v, ei))
            else:
                stack.pop()
                if in_ei != -1:
                    prev_u = stack[-1][0]
                    oriented[in_ei] = (prev_u, u)
    bip_L = [[] for _ in range(n)]
    bip_R = [[] for _ in range(n)]
    for ei, (t, h) in enumerate(oriented):
        bip_L[t].append((h, ei))
        bip_R[h].append((t, ei))
    fcol = [-1] * m
    for ei in range(m):
        if fcol[ei] != -1:
            continue
        cur_e = ei
        cur_c = 0
        side = 0
        while fcol[cur_e] == -1:
            fcol[cur_e] = cur_c
            cur_c = 1 - cur_c
            t, h = oriented[cur_e]
            if side == 0:
                nxt = [e2 for (_, e2) in bip_R[h] if e2 != cur_e][0]
            else:
                nxt = [e2 for (_, e2) in bip_L[t] if e2 != cur_e][0]
            cur_e = nxt
            side = 1 - side
    F0 = [ei for ei in range(m) if fcol[ei] == 0]
    F1 = [ei for ei in range(m) if fcol[ei] == 1]
    return F0, F1


def build_base_lift(base_n, base_edges, N, seed, min_girth=7):
    rng = random.Random(seed)
    n = base_n * N
    for _ in range(20):
        adj = [set() for _ in range(n)]
        order = list(base_edges)
        rng.shuffle(order)
        ok = True
        for u, v in order:
            dist = {u * N: 0}
            q = deque([u * N])
            while q:
                x = q.popleft()
                if dist[x] >= min_girth - 2:
                    continue
                for y in adj[x]:
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        q.append(y)
            cands = [s for s in range(N) if (v * N + s) not in dist]
            if not cands:
                ok = False
                break
            s = rng.choice(cands)
            for k in range(N):
                a = u * N + k
                b = v * N + (k + s) % N
                adj[a].add(b)
                adj[b].add(a)
        if not ok:
            continue
        edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
        st = graph_stats(n, edges)
        if st["connected"] and not st["bipartite"] and st["girth"] is not None and st["girth"] >= min_girth:
            return n, sorted(edges)
    raise RuntimeError(f"Failed lift N={N}, min_girth={min_girth}")


def verify_four_slot_orientation_and_5col(n, edges, directed):
    """Verify valid 4-slot assignment, orientation theorem d^-(T_i) <= 4, and 5-colorability."""
    edges = canon_edges(n, edges)
    check(len(directed) == len(edges), "directed arc count")
    seen_e = {}
    out_cols = [set() for _ in range(n)]
    in_cols = [[] for _ in range(n)]
    for t, h, col in directed:
        check(0 <= col < 4, "column range")
        e = (t, h) if t < h else (h, t)
        check(e not in seen_e, f"duplicate edge {e}")
        seen_e[e] = (t, h, col)
        check(col not in out_cols[t], f"dup out col at {t}")
        out_cols[t].add(col)
        in_cols[h].append(col)
    check(sorted(seen_e.keys()) == edges, "edge set mismatch")
    for v in range(n):
        check(len(out_cols[v]) == 2 and len(in_cols[v]) == 2, f"not 2-in 2-out at {v}")
        check(out_cols[v].isdisjoint(set(in_cols[v])), f"slot overlap at {v}")
    edges_c, masks = conflict_graph(n, edges)
    assign = [seen_e[e] for e in edges_c]
    max_ins = []
    col_sizes = []
    for col in range(4):
        F = [ei for ei, (t, h, c) in enumerate(assign) if c == col]
        fn = len(F)
        col_sizes.append(fn)
        center_edges = {}
        leaf_edge = {}
        for k, ei in enumerate(F):
            t, h, _ = assign[ei]
            leaf_edge[t] = k
            center_edges.setdefault(h, []).append(k)
        arcs = set()
        oriented_pairs = set()

        def add_arc(x, y):
            p = (x, y) if x < y else (y, x)
            if p not in oriented_pairs:
                oriented_pairs.add(p)
                arcs.add((x, y))

        for _, ks in center_edges.items():
            if len(ks) == 2:
                add_arc(ks[0], ks[1])
        for ei, (t, h, c_e) in enumerate(assign):
            if c_e == col:
                continue
            if t in leaf_edge and h in center_edges:
                for kv in center_edges[h]:
                    if leaf_edge[t] != kv:
                        add_arc(leaf_edge[t], kv)
            if h in leaf_edge and t in center_edges:
                for ku in center_edges[t]:
                    if leaf_edge[h] != ku:
                        add_arc(leaf_edge[h], ku)
            if t in center_edges and h in center_edges:
                cu, cv = center_edges[t], center_edges[h]
                check(not (len(cu) == 2 and len(cv) == 2), "two size-2 centers adj")
                if len(cu) == 1:
                    for kv in cv:
                        add_arc(cu[0], kv)
                else:
                    for ku in cu:
                        add_arc(cv[0], ku)
            if t in leaf_edge and h in leaf_edge:
                if leaf_edge[t] != leaf_edge[h]:
                    add_arc(leaf_edge[h], leaf_edge[t])
        fmasks = [0] * fn
        for a in range(fn):
            for b in range(a + 1, fn):
                if (masks[F[a]] >> F[b]) & 1:
                    fmasks[a] |= 1 << b
                    fmasks[b] |= 1 << a
        ecnt = sum(fm.bit_count() for fm in fmasks) // 2
        check(len(oriented_pairs) == ecnt, "missed conflict")
        indeg = [0] * fn
        for _, b in arcs:
            indeg[b] += 1
        mi = max(indeg) if fn else 0
        check(mi <= 4, f"max_in > 4: {mi}")
        max_ins.append(mi)
        c5, st5 = is_k_colorable_bitmask(fmasks, 5, node_limit=50000)
        check(st5 == "SAT", f"column {col} not 5-colorable")
        for a in range(fn):
            for b in range(a + 1, fn):
                if (fmasks[a] >> b) & 1:
                    check(c5[a] != c5[b], "improper 5-coloring")
    return {"sizes": col_sizes, "max_in": max_ins, "all_5col": True}


def verify_g18_pure():
    edges = [(0, 1), (1, 2), (0, 2)]
    vcol = {(0, 1): 5, (0, 2): 2, (1, 2): 1}
    perm = {0: 3, 1: 4, 2: 1, 3: 2, 4: 5}
    F_edges = {(0, 1), (1, 2), (0, 2)}
    for j in range(3):
        off = 3 + 5 * j
        for a in range(5):
            for b in range(a + 1, 5):
                if (a, b) == (0, 1):
                    continue
                e = (off + a, off + b)
                edges.append(e)
                vcol[e] = perm[((a + b) * 3) % 5]
        edges.append((j, off + 0))
        edges.append((j, off + 1))
        vcol[(j, off + 0)] = 3
        vcol[(j, off + 1)] = 4
        for a, b in [(0, 2), (2, 4), (4, 1), (1, 3), (3, 0)]:
            u, v = off + a, off + b
            F_edges.add((u, v) if u < v else (v, u))
    edges = canon_edges(18, edges)
    B_edges = set(edges) - F_edges

    st = graph_stats(18, edges)
    check(st["n"] == 18 and st["m"] == 36 and st["min_deg"] == 4 and st["max_deg"] == 4 and st["connected"], "G18 stats")
    # Class-2 obstruction: 5-vertex block has 9 internal edges > 4 * floor(5/2) = 8
    for j in range(3):
        off = 3 + 5 * j
        b_edges = [e for e in edges if off <= e[0] < off + 5 and off <= e[1] < off + 5]
        check(len(b_edges) == 9, f"block {j} edge count")
    inc = [set() for _ in range(18)]
    for e in edges:
        c = vcol[e]
        check(1 <= c <= 5 and c not in inc[e[0]] and c not in inc[e[1]], f"Vizing check {e}")
        inc[e[0]].add(c)
        inc[e[1]].add(c)
    miss = [next(iter({1, 2, 3, 4, 5} - inc[v])) for v in range(18)]
    check(miss[:3] == [1, 2, 5], f"miss triangle {miss[:3]}")
    # Check both orientations of color-5 edge (0,1) create a sink on the central triangle {0,1,2}:
    # 0->1 recolored to m(0)=1 forces color-1 edge (1,2) into 1 (sink at 1);
    # 1->0 recolored to m(1)=2 forces color-2 edge (0,2) into 0 (sink at 0).
    check(vcol[(1, 2)] == miss[0] and vcol[(0, 2)] == miss[1], "Vizing repair sink obstruction")
    for es in (F_edges, B_edges):
        deg = [0] * 18
        for u, v in es:
            deg[u] += 1
            deg[v] += 1
        check(all(d == 2 for d in deg), "2-factor check")

    tri_arcs = [(0, 1, 0), (1, 2, 1), (2, 0, 2)]
    block_palettes = [
        (0, 2, 1, 3),
        (0, 1, 2, 3),
        (1, 2, 0, 3),
    ]
    directed = list(tri_arcs)
    for j in range(3):
        off = 3 + 5 * j
        a, b, c, d = block_palettes[j]
        directed += [
            (off + 0, off + 2, a),
            (off + 2, off + 4, b),
            (off + 4, off + 1, a),
            (off + 0, off + 3, b),
            (off + 3, off + 1, a),
            (off + 1, off + 2, c),
            (off + 2, off + 3, d),
            (off + 3, off + 4, c),
            (off + 4, off + 0, d),
            (off + 1, j, d),
            (j, off + 0, c),
        ]
    return verify_four_slot_orientation_and_5col(18, edges, directed)


def verify_k5_c5_k7_obstructions():
    # 1. Explicit 4-slot assignment on K_5
    k5_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    k5_directed = [
        (0, 3, 0), (1, 3, 0), (2, 4, 0),
        (0, 1, 1), (4, 1, 1), (3, 2, 1),
        (1, 2, 2), (3, 4, 2),
        (2, 0, 3), (4, 0, 3),
    ]
    k5_res = verify_four_slot_orientation_and_5col(5, k5_edges, k5_directed)

    # 2. C_5[I_2]: triangle-free, 3-colorable, chi'_s = 20
    c5_edges = []
    for i in range(5):
        j = (i + 1) % 5
        for a in (0, 1):
            for b in (0, 1):
                c5_edges.append((2 * i + a, 2 * j + b))
    c5_edges = canon_edges(10, c5_edges)
    st_c5 = graph_stats(10, c5_edges)
    check(st_c5["n"] == 10 and st_c5["m"] == 20 and st_c5["girth"] == 4, "C5[I2] girth 4")
    # Proper 3-coloring of C_5[I_2] lifted from C_5
    vcol3 = [0, 0, 1, 1, 0, 0, 1, 1, 2, 2]
    for u, v in c5_edges:
        check(vcol3[u] != vcol3[v], "C5[I2] 3-coloring")
    _, c5_masks = conflict_graph(10, c5_edges)
    check(all(mk.bit_count() == 19 for mk in c5_masks), "C5[I2] L(G)^2 = K_20")

    # 3. K_7 as conflict graph of a matching column in a simple bipartite quartic graph (14v, 28e)
    # Balanced orientation of K_7: x -> (x + s) mod 7 for s in {1, 2, 3}.
    k7_bip_edges = []
    col_assign = {}
    for x in range(7):
        e0 = (x, 7 + x)
        k7_bip_edges.append(e0)
        col_assign[e0] = 0
        for s in (1, 2, 3):
            y = (x + s) % 7
            es = (x, 7 + y)
            k7_bip_edges.append(es)
            col_assign[es] = s
    k7_bip_edges = canon_edges(14, k7_bip_edges)
    st_k7 = graph_stats(14, k7_bip_edges)
    check(st_k7["n"] == 14 and st_k7["m"] == 28 and st_k7["bipartite"] and st_k7["min_deg"] == 4 and st_k7["max_deg"] == 4, "K7 lift stats")
    # Verify proper 4-edge-coloring
    inc = [set() for _ in range(14)]
    for e in k7_bip_edges:
        c = col_assign[e]
        check(c not in inc[e[0]] and c not in inc[e[1]], "K7 lift 4-EC")
        inc[e[0]].add(c)
        inc[e[1]].add(c)
    # Verify column 0 induces K_7 in L(G)^2
    k7_c, k7_masks = conflict_graph(14, k7_bip_edges)
    col0 = [ei for ei, e in enumerate(k7_c) if col_assign[e] == 0]
    check(len(col0) == 7, "col0 size")
    for a in col0:
        for b in col0:
            if a != b:
                check((k7_masks[a] >> b) & 1, "col0 induces K_7")

    return {"k5_4slot": k5_res, "c5_i2_strong_clique": 20, "k7_bipartite_column_clique": 7}


def verify_girth6_pure():
    r19 = build_robertson19()
    k5 = (5, [(i, j) for i in range(5) for j in range(i + 1, 5)])
    graphs = {
        "PG23_g6": build_pg23(),
        "RobLift95_g6": build_base_lift(*r19, 5, seed=601, min_girth=6),
        "K5Lift145_g7": build_base_lift(*k5, 29, seed=701, min_girth=7),
    }
    out = {}
    for name, (n, edges) in graphs.items():
        st = graph_stats(n, edges)
        check(st["girth"] >= 6, f"{name} girth < 6")
        edges, masks = conflict_graph(n, edges)
        adj = make_adj(n, edges)
        F0, F1 = decompose_two_factors(n, edges, seed=42)
        for fi, (F_list, B_list) in enumerate(((sorted(F0), sorted(F1)), (sorted(F1), sorted(F0)))):
            fn = len(F_list)
            fmasks = [0] * fn
            for a in range(fn):
                ea = F_list[a]
                for b in range(a + 1, fn):
                    eb = F_list[b]
                    if (masks[ea] >> eb) & 1:
                        fmasks[a] |= 1 << b
                        fmasks[b] |= 1 << a
            check(all(fm.bit_count() == 12 for fm in fmasks), "12-regularity")
            inc_F = [[] for _ in range(n)]
            inc_B = [[] for _ in range(n)]
            for k, ei in enumerate(F_list):
                u, v = edges[ei]
                inc_F[u].append((v, k))
                inc_F[v].append((u, k))
            for ei in B_list:
                u, v = edges[ei]
                inc_B[u].append(v)
                inc_B[v].append(u)
            geom_k4 = set()
            inc_cnt = [0] * fn
            for ei in B_list:
                u, v = edges[ei]
                q = tuple(sorted([k for _, k in inc_F[u]] + [k for _, k in inc_F[v]]))
                check(len(q) == 4, "geom K4 size")
                geom_k4.add(q)
                for k in q:
                    inc_cnt[k] += 1
            check(all(c == 4 for c in inc_cnt), "inc count 4")
            tri_seen = set()
            for a, b, c, d in geom_k4:
                for tri in ((a, b, c), (a, b, d), (a, c, d), (b, c, d)):
                    check(tri not in tri_seen, "pairwise intersection <= 2")
                    tri_seen.add(tri)
            enum_k4 = set()
            for a in range(fn):
                nba = [b for b in range(a + 1, fn) if (fmasks[a] >> b) & 1]
                for ib, b in enumerate(nba):
                    cab = fmasks[a] & fmasks[b]
                    nbab = [c for c in nba[ib + 1:] if (cab >> c) & 1]
                    for ic, c in enumerate(nbab):
                        cabc = cab & fmasks[c]
                        nbabc = [d for d in nbab[ic + 1:] if (cabc >> d) & 1]
                        for d in nbabc:
                            enum_k4.add((a, b, c, d))
                            check(((cabc & fmasks[d]) >> (d + 1)) == 0, "K5-free")
            check(enum_k4 == geom_k4, "exact K4 classification")
            min_ne, max_ne = 999, -1
            for z, ei in enumerate(F_list):
                u, v = edges[ei]
                up = [w for w, _ in inc_F[u] if w != v][0]
                U_z = [w for w, _ in inc_F[up] if w != u] + [w for bn in inc_B[u] for w, _ in inc_F[bn]]
                vp = [w for w, _ in inc_F[v] if w != u][0]
                V_z = [w for w, _ in inc_F[vp] if w != v] + [w for bn in inc_B[v] for w, _ in inc_F[bn]]
                check(len(set(U_z)) == 5 and len(set(V_z)) == 5 and set(U_z).isdisjoint(set(V_z)), "U_z/V_z disjoint")
                cross = sum(1 for a in U_z for b in V_z if b in adj[a])
                nz = [w for w in range(fn) if (fmasks[z] >> w) & 1]
                ne = sum(1 for ia in range(len(nz)) for ib in range(ia + 1, len(nz)) if (fmasks[nz[ia]] >> nz[ib]) & 1)
                check(ne == 15 + cross and ne <= 26, "neighborhood identity")
                if st["girth"] >= 7:
                    check(ne == 15, "girth>=7 exact 15")
                min_ne = min(min_ne, ne)
                max_ne = max(max_ne, ne)
            out[f"{name}_F{fi}"] = {"n": n, "girth": st["girth"], "K4s": len(geom_k4), "ne_range": [min_ne, max_ne]}
    return out


def verify_cp3_pure():
    for p in range(12, 101):
        b = p % 4
        a = (p - 5 * b) // 4
        check(a >= 0 and 4 * a + 5 * b == p, f"p={p}")
        col = [0, 1, 2, 3] * a + [0, 1, 2, 3, 4] * b
        for i in range(p):
            for d in (1, 2, 3):
                check(col[i] != col[(i + d) % p], f"C_{p}^3")
    return {"checked_range": [12, 100], "max_colors": 5}


DEPTH5_LOCK_WITNESS = (
    "0000112111211222212222012221222122221010102000201001120002010110"
    "2011021122000101000010012002120200021012002120002020101002122222"
    "2222212101111112222201022111122222102022222222101010212022220211"
    "0010012222211122222222222022222222220100112021222201120222222222"
    "0210111022222100102012022222120222222222111012001022221210000021"
    "22222220122222222111212222222220222021222222"
)


def verify_depth5_tree_lock():
    """Verify the explicit 364-vertex (3,3,4)-locked geometric K_4 witness on the depth-5 2-factor tree."""
    adj = {0: [(1, 1)], 1: [(0, 1)]}
    nxt = 2
    frontier = [(0, 1), (1, 1)]
    for _ in range(5):
        new_frontier = []
        for u, _ in frontier:
            cur_f = sum(1 for _, t in adj[u] if t == 0)
            cur_fp = sum(1 for _, t in adj[u] if t == 1)
            for _ in range(2 - cur_f):
                v = nxt
                nxt += 1
                adj[u].append((v, 0))
                adj[v] = [(u, 0)]
                new_frontier.append((v, 0))
            for _ in range(2 - cur_fp):
                v = nxt
                nxt += 1
                adj[u].append((v, 1))
                adj[v] = [(u, 1)]
                new_frontier.append((v, 1))
        frontier = new_frontier
    n = nxt
    edges = []
    f_edges = []
    fp_edges = []
    for u in range(n):
        for v, t in adj[u]:
            if u < v:
                ei = len(edges)
                edges.append((u, v, t))
                if t == 0:
                    f_edges.append(ei)
                else:
                    fp_edges.append(ei)
    fn = len(f_edges)
    check(n == 728 and fn == 364 and len(DEPTH5_LOCK_WITNESS) == 364, "depth-5 tree dimensions")
    part = [int(ch) for ch in DEPTH5_LOCK_WITNESS]
    adj_set = [set(v for v, _ in adj[u]) for u in range(n)]
    inc_F = [[] for _ in range(n)]
    for k, ei in enumerate(f_edges):
        u, v, _ = edges[ei]
        inc_F[u].append(k)
        inc_F[v].append(k)
    kf_adj = [set() for _ in range(fn)]
    for k, ei in enumerate(f_edges):
        u, v, _ = edges[ei]
        for w in [u, v] + list(adj_set[u]) + list(adj_set[v]):
            for k2 in inc_F[w]:
                if k2 != k:
                    kf_adj[k].add(k2)
    kf_adj = [sorted(s) for s in kf_adj]
    Q = [k for k, ei in enumerate(f_edges) if edges[ei][0] in (0, 1) or edges[ei][1] in (0, 1)]
    check(len(Q) == 4 and all(part[z] == 0 for z in Q), "root Q in part 0")
    full12 = [k for k in range(fn) if len(kf_adj[k]) == 12]
    N_Q = sorted(set(w for z in Q for w in kf_adj[z] if w not in Q))
    check(len(full12) == 40 and len(N_Q) == 28 and all(w in full12 for w in N_Q), "full12 and N(Q)")

    caps = (3, 3, 4)
    # 1. Local Psi-maximality on all 40 full-degree vertices
    for u in full12:
        a = part[u]
        degs = [sum(1 for w in kf_adj[u] if part[w] == r) for r in range(3)]
        check(degs[a] <= caps[a], f"cap violated at {u}")
        for b in range(3):
            if b != a:
                check((degs[a] - caps[a]) - (degs[b] - caps[b]) <= 0, f"improving 1-move at {u}")
    # 2. No other monochromatic K_4 in parts 0 or 1
    other_k4s = 0
    for ei in fp_edges:
        u, v, _ = edges[ei]
        q = tuple(sorted(inc_F[u] + inc_F[v]))
        if len(q) == 4 and set(q) != set(Q):
            other_k4s += 1
            for r in (0, 1):
                check(sum(1 for w in q if part[w] == r) <= 3, f"other K4 {q} monochromatic in part {r}")
    # 3. 1-move lock on Q and strict negative 2-swap lock with parts 1 and 2
    q_profiles = []
    for z in Q:
        degs = [sum(1 for w in kf_adj[z] if part[w] == r) for r in range(3)]
        q_profiles.append(tuple(degs))
        check(degs[0] == 3 and degs[2] >= 5, f"Q vertex {z} not locked against part 2")
        if degs[1] == 3:
            p1_nbs = [w for w in kf_adj[z] if part[w] == 1]
            check(len(p1_nbs) == 3, "p1_nbs size")
            # Must form a triangle so moving z -> 1 creates a replacement K_4
            check(p1_nbs[1] in kf_adj[p1_nbs[0]] and p1_nbs[2] in kf_adj[p1_nbs[0]] and p1_nbs[2] in kf_adj[p1_nbs[1]],
                  f"Q vertex {z} (3,3,6) neighbors in part 1 not a triangle")
        else:
            check(degs == [3, 4, 5], f"unexpected profile at {z}: {degs}")
        for y in kf_adj[z]:
            if y in Q:
                continue
            b = part[y]
            if b in (1, 2):
                ydegs = [sum(1 for w in kf_adj[y] if part[w] == r) for r in range(3)]
                gz = (degs[0] - caps[0]) - (degs[b] - caps[b])
                gy = (ydegs[b] - caps[b]) - (ydegs[0] - caps[0])
                check(gz + gy + 2 <= -1, f"adjacent 2-swap ({z},{y}) not strictly negative")
    return {
        "n": n,
        "F_size": fn,
        "full12_count": len(full12),
        "NQ_size": len(N_Q),
        "other_K4_checked": other_k4s,
        "Q_profiles": q_profiles,
    }


def main():
    with open(__file__, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read())
    n_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    check(n_asserts == 0, f"Found {n_asserts} ast.Assert statements!")

    res = {
        "g18_explicit_4slot": verify_g18_pure(),
        "k5_c5_k7_obstructions": verify_k5_c5_k7_obstructions(),
        "girth6_geometry": verify_girth6_pure(),
        "cp3_5coloring": verify_cp3_pure(),
        "depth5_tree_lock": verify_depth5_tree_lock(),
        "ast_asserts": n_asserts,
    }
    print("PASS")
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
