# 证明路线图：Seelmann 序列是正整数排列（OEIS A268642）

**状态**：✅ **已完全证明（Lean 4 零 `sorry`、零警告、仅用标准公理）**

**目标定理**（[`Seelmann.lean`](Seelmann.lean)）：

```lean
theorem seelmann_pos (n : ℕ) : 0 < seelmann n
theorem seelmann_injective : Function.Injective seelmann
theorem seelmann_surjective (m : ℕ) (hm : 0 < m) : ∃ n, seelmann n = m
```

**定理**：从 $a(1) = 1$ 出发，记 $H(t) = \lceil t / 2 \rceil = \lfloor (t + 1) / 2 \rfloor$ 。若 $H(a(n))$ 尚未在前缀中出现，则令 $a(n + 1) = H(a(n))$ （称为 **H-步**）；否则令 $a(n + 1) = 3 a(n)$ （称为 **T-步**）。则每个正整数在序列中**恰好出现一次**。

---

## 1. 完整证明逻辑链（总览）

记前缀集合 $S_n = \lbrace a(0), \dots, a(n) \rbrace$ （在 Lean 中对应 `seelmannRev n`）。整套证明只依赖两个核心结构机制：**前缀对“除以 3”的封闭性**（解决单射性）与**二进制禁止锥 + $\log_2 3$ 无理旋转**（解决满射性）：

```mermaid
flowchart TD
    P0["基础引理: a(n) > 0 与精确区间刻画 H^k(t) = y ⇔ (y-1)2^k < t ≤ y 2^k"]
    P1["关键引理 1: H^k(3z) = 3y ⇒ H^k(z) = y"]
    P2["关键引理 2: 前向 H-封闭 (u ∈ S_r ⇒ H^k(u) ∈ S_{r+k})"]
    P3["核心不变式 (强归纳): S_n 无重复 (Nodup) 且对除以 3 封闭 (3y ∈ S_n ⇒ y ∈ S_n)"]
    INJ["定理 1: seelmann_injective (单射 ✅)"]
    C1["推论: 任意 M 存在 N_0 使 n ≥ N_0 ⇒ a(n) ≥ M，且存在无穷多个 T-步"]
    C2["单段 H-游程精确漂移界: 1 ≤ 2^h v / x < M / (M - 1)"]
    C3["Dirichlet 鸽巢原理: log 3 / log 2 无理 ⇒ 一致命中步数 R(m)"]
    SURJ["定理 2: seelmann_surjective (满射 ✅)"]

    P0 --> P1 --> P3
    P0 --> P2 --> P3
    P3 --> INJ
    INJ --> C1 --> C2 --> SURJ
    P2 --> SURJ
    C3 --> SURJ
```

---

## 2. 证明要点拆解

### 2.1 第一部分：单射性（`seelmann_injective` ✅）

* **区间刻画（`halfCeil_iter_iff`）**：对任意 $k \ge 0$ 与 $t, y \ge 1$ ，
  $$H^k(t) = y \iff (y - 1) 2^k < t \le y \cdot 2^k.$$
* **除以 3 交换引理（`halfCeil_iter_div_three`）**：若 $H^k(3z) = 3y$ （ $z, y \ge 1$ ），则由 $3(y - 1) = 3y - 3 < 3y - 1$ 立刻得 $(y - 1) 2^k < z \le y \cdot 2^k$ ，即 $H^k(z) = y$ 。
* **前向 $H$-封闭（`halfCeil_iter_mem`）**：若 $u \in S_r$ 且 $r + k \le n$ ，则 $H^k(u) \in S_n$ 。
* **核心强归纳不变式（`seelmannRev_invariant`）**：对所有 $n$ ， $S_n$ 同时满足无重复（`Nodup`）且对除以 3 封闭（ $3y \in S_n \implies y \in S_n$ ）：
  1. **T-步**（ $a(n + 1) = 3 a(n)$ ）：若 $3 a(n) \in S_{n-1}$ ，由 $S_{n-1}$ 对除以 3 封闭推出 $a(n) \in S_{n-1}$ ，与 $S_n$ 的 `Nodup` 矛盾；而新元素 $3 a(n)$ 的三分之一 $a(n)$ 已在 $S_n$ 中，封闭性保持。
  2. **H-步**（ $a(n + 1) = H(a(n)) \notin S_n$ ）：无重复直接成立。若 $a(n + 1) = 3y$ ，沿连续 H-游程回溯至其起点 T-步 $a(m) = 3 a(m - 1)$ （ `exists_triple_ancestor` ），记 $z = a(m - 1)$ 、 $k = n + 1 - m$ ，则 $H^k(3z) = 3y \implies H^k(z) = y$ 。因 $z \in S_{m-1}$ 且 $(m - 1) + k = n$ ，由前向 $H$-封闭立刻得 $y \in S_n$ 。

### 2.2 第二部分：满射性（`seelmann_surjective` ✅）

反设某个 $m \ge 2$ 从未出现。

1. **禁止二进制锥**：由前向 $H$-封闭，对所有 $n, k \ge 0$ 必有 $a(n) \notin ((m - 1) 2^k, \thinspace m \cdot 2^k]$ 。
2. **最终大与无穷 T-步**：由单射性，对任意 $M$ 存在 $N_0$ 使所有 $n \ge N_0$ 满足 $a(n) \ge M$ （`exists_eventually_ge`）；且不可能从某步起永远走 H-步（否则必落到 $1 = a(0)$ 与单射矛盾），故存在无穷多个连续 T-步 $t_0 < t_1 < \dots$ （`tSeq`）。
3. **单段与累积漂移界（`halfCeil_run_bounds'`、`tSeq_drift`）**：每段从 $x = 3 a(t_r)$ 走 $h$ 步 H 到 $v = a(t_{r+1}) \ge M$ 精确满足 $x \le 2^h v < x \cdot \frac{M}{M - 1}$ 。累乘 $j$ 段得存在 $H_j \in \mathbb{N}$ 满足
   $$3^j a(t_0) \le 2^{H_j} a(t_j) \le 3^j a(t_0) \left(\frac{M}{M - 1}\right)^j.$$
4. **无理旋转一致命中（`log2_three_ne_rat`、`exists_rotation_hit`）**：因 $2^k \ne 3^q$ （奇偶性）， $\alpha = \frac{\log 3}{\log 2}$ 为无理数。取松弛因子 $c = \frac{2m - 1}{2m - 2} \in (1, \frac{m}{m - 1})$ 与窗宽 $\delta = \log_2 \frac{m / c}{m - 1} > 0$ 。由 Dirichlet 鸽巢原理，存在仅依赖于 $m$ 的一致步数 $R$ ，使对任意初值 $a(t_0)$ 均存在 $j \le R$ 与 $L \in \mathbb{Z}$ 满足 $(m - 1) 2^L < 3^j a(t_0) < \frac{m}{c} 2^L$ 。
5. **收尾矛盾**：选定 $M > m$ 使 $(\frac{M}{M - 1})^R < c$ ，再按 $M$ 取 $N_0$ 。于是 $(m - 1) 2^L < 2^{H_j} a(t_j) < m \cdot 2^L$ ；由 $a(t_j) \ge M > m$ 得 $K = L - H_j \ge 1$ ，故 $a(t_j) \in ((m - 1) 2^K, \thinspace m \cdot 2^K]$ ，与禁止二进制锥矛盾。 $\blacksquare$

---

## 3. Lean 4 形式化清单（[`Seelmann.lean`](Seelmann.lean)）

| 定理 / 引理 | Lean 名称 | 状态 |
| --- | --- | --- |
| 全部项为正 | `seelmann_pos` | ✅ 0 `sorry` |
| 精确区间刻画与除以 3 交换 | `halfCeil_iter_iff`、`halfCeil_iter_div_three` | ✅ 0 `sorry` |
| 核心不变式（`Nodup` + 除以 3 封闭） | `seelmannRev_invariant` | ✅ 0 `sorry` |
| **主定理 Part 1：单射性** | `seelmann_injective` | ✅ 0 `sorry` |
| 连续 T-步累积漂移界 | `tSeq_drift` | ✅ 0 `sorry` |
| $\log 3 / \log 2$ 无理性与一致鸽巢命中 | `log2_three_ne_rat`、`exists_rotation_hit` | ✅ 0 `sorry` |
| **主定理 Part 2：满射性** | `seelmann_surjective` | ✅ 0 `sorry` |

---

## 进度批注（Progress Log）

> 每次对该问题的更新都应同步刷新阶段状态，并在下方追加带日期的批注。

* **2026-12-17**：建立占位路线图，对应 [`Seelmann.lean`](Seelmann.lean) 中已陈述的热身引理 `seelmann_pos` 与主猜想 `seelmann_injective`、`seelmann_surjective`。
* **2026-12-18**：统一转为中文并校验公式格式。
* **2026-12-19（✅ 完证收官！）**：在 [`Seelmann.lean`](Seelmann.lean) 中完成 **OEIS A268642 的完整零 `sorry` 证明**（`seelmann_pos`、`seelmann_injective`、`seelmann_surjective` 全部编译通过，0 警告，仅用 Lean 标准公理）。单射性由“前缀 `seelmannRev n` 对除以 3 封闭”强归纳一步击穿；满射性由“禁止二进制锥 + 精确 H-游程漂移界 + $\log_2 3$ 无理旋转 Dirichlet 鸽巢原理”严格完证。
