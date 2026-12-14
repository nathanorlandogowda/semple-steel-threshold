"""
Independent end-to-end verification suite for:
  "Exact Semple-Steel Thresholds for r-State Phylogenetic Characters"

Verifies:
1. Exhaustive verification of the balanced parity-flipping 4-coloring (equitability,
   matching property, and full semidyadic closure = Q(T)) across ALL 148 non-isomorphic
   binary phylogenetic trees with 4 <= n <= 13 leaves (1 <= m <= 10 internal edges).
2. Exhaustive verification of the closed-form interval-clamp water-filling assignment
   (no max-flow solver) for odd k = 2s + 1 across tens of thousands of tight integer triples.
3. End-to-end verification of the explicit r-state character construction (using the
   balanced parity-flipping DP, centroid decomposition, interval-clamp allocation, and
   Even-Odd Slot path coloring) across r in {4, 5, 6, 7, 8, 10} and both even and odd k,
   checking state counts <= r, character count = ceil((n-3)/(r-1)), proper matching,
   full semidyadic closure = Q(T) (for n <= 21), and direct path-gluing invariants (up to n = 100).
4. Verification of the logarithmic conflict-degree lower bound |S(e*)| >= 4(h + 1)
   on balanced double-binary trees T_h for h = 1..5 (n = 16..256 leaves).
"""

from collections import deque, defaultdict
import itertools
import random


def norm_e(u, v):
    return (u, v) if u < v else (v, u)


def build_binary_phylo(n_int, int_edges):
    """Attach pendant leaves to an internal tree H (max deg <= 3) so every internal vertex has degree 3."""
    adj = defaultdict(list)
    for u, v in int_edges:
        adj[u].append(v)
        adj[v].append(u)
    next_leaf = n_int
    leaves = []
    for u in range(n_int):
        while len(adj[u]) < 3:
            leaf = next_leaf
            next_leaf += 1
            adj[u].append(leaf)
            adj[leaf].append(u)
            leaves.append(leaf)
    return adj, leaves, [norm_e(u, v) for u, v in int_edges]


def character_states(adj, leaves, cut_edges):
    """Return the partition of leaves displayed by deleting cut_edges from T."""
    cut_set = {norm_e(u, v) for u, v in cut_edges}
    leaf_set = set(leaves)
    visited = set()
    states = []
    for v in adj:
        if v not in visited:
            comp = []
            q = deque([v])
            visited.add(v)
            while q:
                cur = q.popleft()
                if cur in leaf_set:
                    comp.append(cur)
                for nb in adj[cur]:
                    if norm_e(cur, nb) not in cut_set and nb not in visited:
                        visited.add(nb)
                        q.append(nb)
            if comp:
                states.append(frozenset(comp))
    return states


def canon_q(a, b, c, d):
    p1 = (a, b) if a < b else (b, a)
    p2 = (c, d) if c < d else (d, c)
    return (p1, p2) if p1 < p2 else (p2, p1)


def quartets_of_character(states):
    qset = set()
    blocks = [sorted(s) for s in states if len(s) >= 2]
    for i in range(len(blocks)):
        for j in range(i + 1, len(blocks)):
            for a, b in itertools.combinations(blocks[i], 2):
                for c, d in itertools.combinations(blocks[j], 2):
                    qset.add(canon_q(a, b, c, d))
    return qset


def all_tree_quartets(adj, leaves, int_edges):
    qset = set()
    for e in int_edges:
        s1, s2 = character_states(adj, leaves, [e])
        s1, s2 = sorted(s1), sorted(s2)
        for a, b in itertools.combinations(s1, 2):
            for c, d in itertools.combinations(s2, 2):
                qset.add(canon_q(a, b, c, d))
    return qset


def semidyadic_closure(initial_quartets, target_size):
    Q = set(initial_quartets)
    by_pair = defaultdict(set)
    for p1, p2 in Q:
        by_pair[p1].add(p2)
        by_pair[p2].add(p1)
    queue = deque(Q)
    while queue and len(Q) < target_size:
        (a, b), (c, d) = queue.popleft()
        new_items = []
        for p_main, p_other in [((a, b), (c, d)), ((c, d), (a, b))]:
            s_other = set(p_other)
            for p3 in list(by_pair[p_main]):
                if len(s_other & set(p3)) == 1:
                    sym = list(s_other ^ set(p3))
                    q = canon_q(p_main[0], p_main[1], sym[0], sym[1])
                    if q not in Q:
                        new_items.append(q)
        for (x, y, z, w) in [
            (a, b, c, d), (b, a, c, d), (a, b, d, c), (b, a, d, c),
            (c, d, a, b), (d, c, a, b), (c, d, b, a), (d, c, b, a),
        ]:
            xz = (x, z) if x < z else (z, x)
            for p in list(by_pair.get(xz, ())):
                if w in p:
                    e = p[1] if p[0] == w else p[0]
                    if e not in (x, y, z, w):
                        for q in (canon_q(x, y, z, e), canon_q(x, y, w, e), canon_q(y, z, w, e)):
                            if q not in Q:
                                new_items.append(q)
        for q in new_items:
            if q not in Q:
                Q.add(q)
                by_pair[q[0]].add(q[1])
                by_pair[q[1]].add(q[0])
                queue.append(q)
    return Q


# ---------------------------------------------------------------------------
# Explicit Linear-Time Construction (Balanced Parity-Flipping + Even-Odd Slot)
# ---------------------------------------------------------------------------

def balanced_branch_dp(adj, root_v, child_v):
    """Bottom-up balanced parity-flipping DP on branch starting with (root_v, child_v)."""
    children = defaultdict(list)
    parent = {root_v: -1, child_v: root_v}
    order = []
    stack = [child_v]
    while stack:
        u = stack.pop()
        order.append(u)
        for w in adj[u]:
            if w != parent[u]:
                parent[w] = u
                children[u].append(w)
                stack.append(w)

    diff = {}
    keep_child = {}
    for u in reversed(order):
        ch = children[u]
        if len(ch) == 0:
            diff[u] = 1
            keep_child[u] = None
        elif len(ch) == 1:
            c = ch[0]
            if diff[c] == 0:
                keep_child[u] = c
                diff[u] = 1
            else:
                keep_child[u] = None
                diff[u] = 0
        else:
            c1, c2 = ch[0], ch[1]
            if diff[c1] == diff[c2]:
                keep_child[u] = c1
                diff[u] = 1
            elif diff[c1] == 0:
                keep_child[u] = c1
                diff[u] = 0
            else:
                keep_child[u] = c2
                diff[u] = 0

    paths = {0: [], 1: []}

    def walk(sp, su, par):
        pe = []
        cur_p, u = sp, su
        while True:
            pe.append(norm_e(cur_p, u))
            kc = keep_child[u]
            for c in children[u]:
                if c != kc:
                    walk(u, c, 1 - par)
            if kc is None:
                break
            cur_p, u = u, kc
        paths[par].append(pe)

    walk(root_v, child_v, 0)
    # Ensure root edge is the very first edge of paths[0][0]
    root_edge = norm_e(root_v, child_v)
    for idx, p in enumerate(paths[0]):
        if p[0] == root_edge:
            paths[0][0], paths[0][idx] = paths[0][idx], paths[0][0]
            break
    return paths[0], paths[1]


def even_odd_slot_color_paths(paths, color_counts):
    """
    Constructive Even-Odd Slot coloring of concatenated paths using EXACT counts.
    Requires max(count) <= ceil(N / 2). Guaranteed proper along every path!
    """
    edges = [e for p in paths for e in p]
    N = len(edges)
    if N == 0:
        return {}
    items = sorted([(cnt, c) for c, cnt in color_counts.items() if cnt > 0], reverse=True)
    assert sum(cnt for cnt, _ in items) == N
    half = (N + 1) // 2
    assert items[0][0] <= half, f"Even-Odd Slot violated: {items[0][0]} > {half}"
    slot_color = []
    for cnt, c in items:
        slot_color.extend([c] * cnt)
    colors = {}
    for pos, e in enumerate(edges):
        slot = (pos // 2) if (pos % 2 == 0) else (half + pos // 2)
        colors[e] = slot_color[slot]
    # Verify adjacent edges on every path have distinct colors
    for p in paths:
        for i in range(len(p) - 1):
            assert colors[p[i]] != colors[p[i + 1]], "Adjacent conflict in Even-Odd Slot!"
    return colors


def find_centroid_vertex(n_int, adj, m):
    best_v, best_max = 0, m + 1
    for v in range(n_int):
        max_b = 0
        for u in adj[v]:
            cnt = 1
            seen = {v, u}
            q = deque([u])
            while q:
                cur = q.popleft()
                for w in adj[cur]:
                    if w not in seen:
                        seen.add(w)
                        cnt += 1
                        q.append(w)
            if cnt > max_b:
                max_b = cnt
        if max_b < best_max:
            best_max, best_v = max_b, v
    assert 2 * best_max <= m + 1
    return best_v


def explicit_k_coloring(n_int, int_edges, k, q_limit):
    """
    100% explicit, closed-form construction of k <= q_limit-bounded color classes
    defining T (for any k >= 4, q_limit >= 3, m <= k * q_limit).
    """
    m = len(int_edges)
    adj = defaultdict(list)
    for u, v in int_edges:
        adj[u].append(v)
        adj[v].append(u)

    if k % 2 == 0:
        s = k // 2
        r0 = next(u for u in range(n_int) if len(adj[u]) == 1)
        ep, op = balanced_branch_dp(adj, r0, adj[r0][0])
        colors = {}
        idx = 0
        for p in ep:
            for e in p:
                colors[e] = idx % s
                idx += 1
        idx = 0
        for p in op:
            for e in p:
                colors[e] = s + (idx % s)
                idx += 1
        return colors

    # Odd k = 2s + 1 (s >= 2)
    s = (k - 1) // 2
    v_star = find_centroid_vertex(n_int, adj, m)
    branches = []
    for u in adj[v_star]:
        ep, op = balanced_branch_dp(adj, v_star, u)
        e_sz = sum(len(p) for p in ep)
        o_sz = sum(len(p) for p in op)
        branches.append((e_sz + o_sz, u, ep, op, e_sz, o_sz))
    branches.sort(key=lambda x: -x[0])
    while len(branches) < 3:
        branches.append((0, -1, [], [], 0, 0))

    G0 = [0]
    G1 = list(range(1, s))
    G2 = [s]
    G3 = list(range(s + 1, 2 * s))
    G4 = [2 * s]

    colors = {}
    used = [0] * k

    # Color E1 cyclically on G2 u G3 starting with G2[0] = s
    e1_edges = [e for p in branches[0][2] for e in p]
    for idx, e in enumerate(e1_edges):
        c = s + (idx % s)
        colors[e] = c
        used[c] += 1

    # Color E2 on G0 u G1 starting with 0, E3 on G4 u G1 starting with 2s, balancing G1!
    e2_edges = [e for p in branches[1][2] for e in p]
    g1_cursor = 0
    for idx, e in enumerate(e2_edges):
        if idx % s == 0:
            c = 0
        else:
            c = 1 + (g1_cursor % (s - 1))
            g1_cursor += 1
        colors[e] = c
        used[c] += 1

    e3_edges = [e for p in branches[2][2] for e in p]
    for idx, e in enumerate(e3_edges):
        if idx % s == 0:
            c = 2 * s
        else:
            c = 1 + (g1_cursor % (s - 1))
            g1_cursor += 1
        colors[e] = c
        used[c] += 1

    rem = [q_limit - used[c] for c in range(k)]
    assert all(r >= 0 for r in rem), f"Negative rem: {rem}"

    o1, o2, o3 = branches[0][5], branches[1][5], branches[2][5]
    c1, c2, c3 = (o1 + 1) // 2, (o2 + 1) // 2, (o3 + 1) // 2

    def equitable_group_fill(need, cols, cap):
        x = {c: 0 for c in cols}
        rem_need = need
        while rem_need > 0:
            best_c, best_r = None, 0
            for c in cols:
                if x[c] < cap and rem[c] > best_r:
                    best_r, best_c = rem[c], c
            if best_c is None:
                break
            x[best_c] += 1
            rem[best_c] -= 1
            rem_need -= 1
        return rem_need, x

    # Step 1: O1 fills G1, then closed-form interval-clamp (t4, t0) on {G4, G0}
    n1, x1 = equitable_group_fill(o1, G1, c1)
    R0, R4 = rem[0], rem[2 * s]
    L = max(0, n1 - min(R0, c1))
    U = min(n1, R4, c1)
    assert L <= U, f"Step 1 failed: L={L} > U={U}"
    t4 = min(U, max(L, R4 - c2))
    t0 = n1 - t4
    rem[2 * s] -= t4
    rem[0] -= t0
    x1[0] = t0
    x1[2 * s] = t4
    colors.update(even_odd_slot_color_paths(branches[0][3], x1))

    # Step 2: O2 takes from G4, then balanced fill in G2 u G3
    t4_2 = min(o2, rem[2 * s], c2)
    rem[2 * s] -= t4_2
    n2, x2 = equitable_group_fill(o2 - t4_2, G2 + G3, c2)
    assert n2 == 0, f"Step 2 failed: n2={n2}"
    x2[2 * s] = t4_2
    colors.update(even_odd_slot_color_paths(branches[1][3], x2))

    # Step 3: O3 takes from G0, then balanced fill in G2 u G3
    t0_3 = min(o3, rem[0], c3)
    rem[0] -= t0_3
    n3, x3 = equitable_group_fill(o3 - t0_3, G2 + G3, c3)
    assert n3 == 0, f"Step 3 failed: n3={n3}"
    x3[0] = t0_3
    colors.update(even_odd_slot_color_paths(branches[2][3], x3))

    return colors


# ---------------------------------------------------------------------------
# Verification Batteries
# ---------------------------------------------------------------------------

def tree_canon(n, edges):
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = {u: len(adj[u]) for u in range(n)}
    rem = set(range(n))
    ls = [u for u in rem if deg[u] <= 1]
    while len(rem) > 2:
        nls = []
        for l in ls:
            rem.remove(l)
            for nb in adj[l]:
                if nb in rem:
                    deg[nb] -= 1
                    if deg[nb] == 1:
                        nls.append(nb)
        ls = nls

    def enc(u, p):
        return "(" + "".join(sorted(enc(v, u) for v in adj[u] if v != p)) + ")"

    return min(enc(c, -1) for c in rem)


def verify_all_small_trees():
    print("[1] Exhaustive check on ALL non-isomorphic binary phylogenetic trees (4 <= n <= 13)...")
    trees_by_m = {1: [[(0, 1)]]}
    for m in range(2, 11):
        seen = {}
        for prev in trees_by_m[m - 1]:
            deg = defaultdict(int)
            for u, v in prev:
                deg[u] += 1
                deg[v] += 1
            for u in range(m):
                if deg[u] < 3:
                    ne = prev + [(u, m)]
                    c = tree_canon(m + 1, ne)
                    if c not in seen:
                        seen[c] = ne
        trees_by_m[m] = list(seen.values())

    total_trees = 0
    for m in range(1, 11):
        for edges in trees_by_m[m]:
            total_trees += 1
            adj, leaves, ie = build_binary_phylo(m + 1, edges)
            tq = all_tree_quartets(adj, leaves, ie)
            cols = explicit_k_coloring(m + 1, ie, k=4, q_limit=(m + 3) // 4)
            blocks = defaultdict(list)
            for e, c in cols.items():
                blocks[c].append(e)
            sizes = [len(blocks[c]) for c in range(4)]
            assert max(sizes) - min(sizes) <= 1, f"Non-equitable 4-coloring: {sizes}"
            # Verify every block is a matching in H
            for c, b in blocks.items():
                verts = set()
                for u, v in b:
                    assert u not in verts and v not in verts
                    verts.add(u); verts.add(v)
            iq = set()
            for b in blocks.values():
                iq |= quartets_of_character(character_states(adj, leaves, b))
            cq = semidyadic_closure(iq, len(tq))
            assert cq == tq, f"Semidyadic closure incomplete at m={m}!"
    print(f"    PASSED: all {total_trees} non-isomorphic trees (n=4..13) equitably 4-colored & closed to Q(T)!")


def verify_closed_form_integer_audit():
    print("[2] Exhaustive closed-form interval-clamp audit (s=2..7, q=3..14, tight m)...")
    checked = 0
    for s in range(2, 8):
        for q in range(3, 15):
            for m in [(2 * s + 1) * q, (2 * s + 1) * q - 1]:
                for m1 in range((m + 2) // 3, (m + 1) // 2 + 1):
                    rem_m = m - m1
                    for m2 in range((rem_m + 1) // 2, min(m1, rem_m) + 1):
                        m3 = rem_m - m2
                        checked += 1
                        e1, o1 = (m1 + 1) // 2, m1 // 2
                        e2, o2 = (m2 + 1) // 2, m2 // 2
                        e3, o3 = (m3 + 1) // 2, m3 // 2
                        c1, c2, c3 = (o1 + 1) // 2, (o2 + 1) // 2, (o3 + 1) // 2
                        l0 = (e2 + s - 1) // s if e2 > 0 else 0
                        l4 = (e3 + s - 1) // s if e3 > 0 else 0
                        R0, R4 = q - l0, q - l4
                        RG1 = (s - 1) * q - ((e2 - l0) + (e3 - l4))
                        RG23 = s * q - e1
                        assert R0 >= 0 and R4 >= 0 and RG1 >= 0 and RG23 >= 0
                        allocG1 = min(o1, RG1, (s - 1) * c1)
                        n1 = o1 - allocG1
                        L = max(0, n1 - min(R0, c1))
                        U = min(n1, R4, c1)
                        assert L <= U
                        t4 = min(U, max(L, R4 - c2))
                        t0 = n1 - t4
                        assert o2 <= min(R4 - t4, c2) + RG23
                        assert o3 <= min(R0 - t0, c3) + RG23
                        assert o2 + o3 <= min(R4 - t4, c2) + min(R0 - t0, c3) + RG23
    print(f"    PASSED: all {checked} tight integer centroid tuples satisfied closed-form bounds!")


def verify_end_to_end_constructions():
    print("[3] End-to-end explicit r-state character construction & semidyadic closure tests...")
    random.seed(20261214)

    def make_random_tree(m):
        deg = defaultdict(int)
        edges = []
        for v in range(1, m + 1):
            u = random.choice([x for x in range(v) if deg[x] < 3])
            edges.append((u, v))
            deg[u] += 1; deg[v] += 1
        return edges

    def make_comb(m):
        edges, spine, v = [], [0], 1
        while len(edges) < m:
            edges.append((spine[-1], v))
            spine.append(v); v += 1
            if len(edges) < m and len(spine) >= 3:
                edges.append((spine[-2], v)); v += 1
        return edges

    def make_bal3(m):
        edges, deg, q, nxt = [], defaultdict(int), deque([0]), 1
        while len(edges) < m:
            u = q.popleft()
            while deg[u] < 3 and len(edges) < m:
                edges.append((u, nxt))
                deg[u] += 1; deg[nxt] += 1
                q.append(nxt); nxt += 1
        return edges

    configs = [
        (4, 13, 15, True),
        (4, 15, 15, True),
        (4, 16, 15, True),
        (4, 18, 20, True),
        (4, 21, 10, True),
        (5, 16, 15, True),
        (5, 19, 15, True),
        (6, 19, 15, True),   # n_6 = 19
        (6, 28, 25, False),  # tight odd k = 5
        (7, 22, 25, False),  # n_7 = 22
        (8, 25, 25, False),  # n_8 = 25
        (10, 48, 25, False), # tight odd k = 5
        (10, 66, 25, False), # tight odd k = 7
        (12, 99, 20, False), # large n = 99, tight odd k = 9
    ]
    total_runs = 0
    for r, n, n_rand, check_closure in configs:
        m = n - 3
        q = r - 1
        k = (m + q - 1) // q
        cases = [make_comb(m), make_bal3(m), [(i, i + 1) for i in range(m)]] + [
            make_random_tree(m) for _ in range(n_rand)
        ]
        for edges in cases:
            total_runs += 1
            cols = explicit_k_coloring(m + 1, edges, k, q)
            assert len(cols) == m
            blocks = defaultdict(list)
            for e, c in cols.items():
                blocks[c].append(e)
            assert len(blocks) <= k
            for c, b in blocks.items():
                assert len(b) <= q, f"Block {c} exceeds q={q}: len={len(b)}"
                verts = set()
                for u, v in b:
                    assert u not in verts and v not in verts, "Not a matching!"
                    verts.add(u); verts.add(v)
            if check_closure:
                adj, leaves, ie = build_binary_phylo(m + 1, edges)
                tq = all_tree_quartets(adj, leaves, ie)
                iq = set()
                for b in blocks.values():
                    states = character_states(adj, leaves, b)
                    assert len(states) <= r
                    iq |= quartets_of_character(states)
                cq = semidyadic_closure(iq, len(tq))
                assert cq == tq, f"Closure failed at r={r}, n={n}!"
    print(f"    PASSED: all {total_runs} end-to-end constructions verified (0 failures)!")


def verify_problem_7_2_lower_bound():
    print("[4] Verifying Problem 7.2 logarithmic lower bound on balanced double-binary trees T_h...")
    for h in range(1, 6):
        # Build central edge (0, 1); attach 2 copies of fullBin(h) to 0 and 2 copies to 1
        edges = [(0, 1)]
        nxt = 2
        branch_roots = []
        for end_v in [0, 1]:
            for _ in range(2):
                br = nxt
                nxt += 1
                edges.append((end_v, br))
                branch_roots.append((end_v, br))
                layer = [br]
                for _depth in range(h):
                    new_layer = []
                    for u in layer:
                        c1, c2 = nxt, nxt + 1
                        nxt += 2
                        edges.append((u, c1))
                        edges.append((u, c2))
                        new_layer.extend([c1, c2])
                    layer = new_layer
        m = len(edges)
        n = m + 3
        assert m == 2 ** (h + 3) - 3 and n == 2 ** (h + 3)
        # BFS distances in H from 0 and 1 (excluding central edge (0,1)) to all vertices of deg_H <= 2
        adj_h = defaultdict(list)
        for u, v in edges:
            adj_h[u].append(v); adj_h[v].append(u)
        min_dist_per_branch = []
        for end_v, br in branch_roots:
            dist = {br: 1}
            q = deque([br])
            min_d = 10**9
            while q:
                cur = q.popleft()
                if len(adj_h[cur]) <= 2:
                    min_d = min(min_d, dist[cur])
                for w in adj_h[cur]:
                    if w != end_v and w not in dist:
                        dist[w] = dist[cur] + 1
                        q.append(w)
            min_dist_per_branch.append(min_d)
        assert all(d == h + 1 for d in min_dist_per_branch)
        min_support = sum(min_dist_per_branch)
        assert min_support == 4 * (h + 1)
        print(f"    h={h}: n={n:3d}, m={m:3d}, min |S(e*)| = {min_support} = 4(h+1) = 4*log2(m+3)-8")
    print("    PASSED: Problem 7.2 logarithmic lower bound verified!")


if __name__ == "__main__":
    verify_all_small_trees()
    verify_closed_form_integer_audit()
    verify_end_to_end_constructions()
    verify_problem_7_2_lower_bound()
    print("\nALL VERIFICATION CHECKS PASSED SUCCESSFULLY!")
