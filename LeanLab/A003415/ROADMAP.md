# 证明路线图：算术导数无非平凡循环（OEIS A003415）

**目标定理**（[`ArithmeticDerivative.lean`](ArithmeticDerivative.lean)）：

```lean
theorem no_nontrivial_cycles (n k : ℕ) (hk : 0 < k) (h : arithDeriv^[k] n = n) :
    arithDeriv n = n
```

这就是 Ufnarovski 与 Åhlander（2003）的 **Conjecture 3**：自然数上的算术导数映射 $n \mapsto n'$ 没有周期 $\ge 2$ 的循环轨道；其全部周期点恰好是不动点 $0$ 与 $p^p$（ $p$ 为素数）。

配套的中文纸面证明、计算记录与文献笔记见 [`notes/`](notes/README.md)（[`proofs.md`](notes/proofs.md)、[`computations.md`](notes/computations.md)、[`literature.md`](notes/literature.md)），计算脚本见 [`scripts/`](scripts/)。

> **诚实说明**：Ufnarovski–Åhlander Conjecture 3——乃至其 $k = 2$ 特例 Conjecture 4——至今仍是开放问题，目前尚无已知的完整证明。本文档整理了一套**发散式、多路线的证明路线图**：
> 1. **第 0 层（Layer 0）** 汇总已经严格证明的结构定理与初等下界（可直接用于 Lean 4 形式化）。
> 2. **第 2 节** 给出从 `no_nontrivial_cycles` 反推再转为正向的**五阶段证明蓝图**与四座最小充分“闭环桥”。
> 3. **第 3 节** 展开六条相对独立的攻关路线，明确每条路线的可行性、阶段目标与失败模式。
> 4. **第 4 节** 规划 Lean 4 模块拆分与迭代顺序，保证每个已证定理零 `sorry` 编译通过。

---

## 0. 核心障碍诊断：为什么 Conjecture 3 至今开放？

记**对数算术导数**为完全加性的有理函数

$$
L(n) = \frac{n'}{n} = \sum_{p \mid n} \frac{v_p(n)}{p} \qquad (n \ge 1).
$$

同时把 $n$ 写作根基与余部之积 $n = \operatorname{rad}(n) \cdot u$ ，其中 $\operatorname{rad}(n) = \prod_{p \mid n} p$ ，余部 $u = \prod_{p \mid n} p^{v_p(n) - 1}$ 。于是

$$
n' = u \cdot B(n), \qquad B(n) := \operatorname{rad}(n) \cdot L(n) = \sum_{p \mid n} v_p(n) \frac{\operatorname{rad}(n)}{p} \in \mathbb{N}.
$$

只要对每个 $p \mid n$ 均有 $0 < v_p(n) < p$ ，逐素数模 $p$ 便有 $B(n) \equiv v_p(n) \thinspace \frac{\operatorname{rad}(n)}{p} \not\equiv 0 \pmod{p}$ ，因此 $\gcd(B(n), n) = 1$ 。也就是说，非平凡循环里的每一步都会把 $n$ 中每个素因子的幂次严格降 $1$ ，并注入一个与 $n$ 完全互素的新因子 $B(n)$ 。

由此可见，挡在完整证明面前的**两道本质障碍**是：

1. **加性与乘性的强混合（素因子再生）**：从 $n$ 到 $n'$ 需要取出分数和的分子 $B(n)$ ，再把 $B(n)$ 的素因子分解喂入下一步。跨越 $k$ 步全局追踪 $B(n)$ 的素因子，与 Agoh–Giuga 猜想、奇完全数及 Collatz 类动力系统面临同类加性-乘性壁垒。
2. **$k = 2$ 与 $k \ge 3$ 的本质分水岭**：
   - 当 $k = 2$ 时，所有高次素数幂都被彻底禁止（ $n, m$ 均无平方因子且互素），问题精确等价于素数倒数埃及分数方程 $\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) = 1$ 。由于 $\sum_{p \le x} \frac{1}{p} \sim \ln\ln x \to \infty$ ，仅靠规模和凸性不等式可以把反例推到极大（4 行即可推到 $10^{56}$ 以上），却永远无法在无穷远处闭合。
   - 当 $k \ge 3$ 时，高次素数幂 $p^e$ （ $2 \le e \le \min(p - 1, k - 1)$ ）重新被允许，使得很小的数也能达到 $L(n_i) > 1$ ；其代价是必须在前一步满足高阶 $p$-adic 整除条件 $p^e \mid B(n_{i-1})$ （同时 $p \nmid n_{i-1}$ ）。

---

## 1. 第 0 层（Layer 0）：已证明的结构基础

以下结论均有完整初等证明（纸面细节见 [`notes/proofs.md`](notes/proofs.md)），构成后面所有攻关路线的公共底座。

| 编号 | 结论 | 数学陈述 | 当前状态 |
| --- | --- | --- | --- |
| **L0.1** | 基础微积分法则 | `0' = 0`、`1' = 0`、`p' = 1`、`(mn)' = m'n + mn'`、`(p^k)' = k p^(k-1)`、`(p^p)' = p^p` | ✅ Lean 已证（[`ArithmeticDerivative.lean`](ArithmeticDerivative.lean)） |
| **L0.2** | 不动点刻画（U–Å 定理 6） | $n' = n \iff n = 0 \lor \exists p \text{ prime}, \thinspace n = p^p$ | ✅ Lean 已证（[`ArithmeticDerivative.lean`](ArithmeticDerivative.lean)） |
| **L0.3** | $p^p$ 倍数发散（U–Å 定理 4） | $p^p \mid n \land n > p^p \implies n^{(k)} \ge n + k \to \infty$ 。故任意非平凡循环中必有 $v_p(n_i) < p$ （对所有 $p, i$ ） | 纸面已证；Lean 待形式化 |
| **L0.4** | 赋值下降（U–Å 定理 5） | $0 < v_p(n) < p \implies v_p(n') = v_p(n) - 1$ 。推论： $k$-循环中 $v_p(n_i) \le \min(p - 1, k - 1)$ ，且 $\gcd(n_0, \dots, n_{k-1}) = 1$ | 纸面已证；Lean 待形式化 |
| **L0.5** | 根基-余部互素分解 | 若 $\forall p \mid n, \quad v_p(n) < p$ ，则 $n' = u \cdot B(n)$ 且 $\gcd(B(n), n) = 1$ | 纸面已证；Lean 待形式化 |
| **L0.6** | 满支撑排除引理 | 对任意有限素数集 $S$ （ $\lvert S \rvert \ge 2$ ），若 $\operatorname{supp}(n) = S$ 且 $\forall p \in S, \quad v_p(n) < p$ ，则 $B(n) \ge \lvert S \rvert \ge 2$ 且与 $\prod_{p \in S} p$ 互素，故 $n'$ 必含 $S$ 外素因子 | 纸面已证；Lean 待形式化 |
| **L0.7** | 乘积守恒与 AM-GM | 沿任意非平凡 $k$-循环，有 $\prod_{i=0}^{k-1} L(n_i) = 1$ 且不全为 $1$ ，从而 $\sum_{i=0}^{k-1} L(n_i) > k$ | 纸面已证；Lean 待形式化 |
| **L0.8** | 2-循环 $\iff$ Conjecture 4 | $(n, m)$ 是非平凡 2-循环 $\iff$ $n, m$ 无平方因子、 $\gcd(n, m) = 1$ 且 $\left(\sum_{p \mid n} \frac{1}{p}\right)\left(\sum_{q \mid m} \frac{1}{q}\right) = 1$ | 纸面已证；Lean 待形式化 |
| **L0.9** | 2-循环初等规模下界 | 任意 2-循环 $(n, m)$ 满足 $\omega(nm) \ge 59$ ， $nm \ge \prod_{p \le 277} p \approx 8.7715 \times 10^{112}$ ， $\max(n, m) > 2.96 \times 10^{56}$ ， $\min(n, m) > 2.1601 \times 10^{56}$ （[`scripts/two_cycle_bounds.py`](scripts/two_cycle_bounds.py) 精确有理数验算） | 纸面已证；Lean 待形式化 |
| **L0.10** | 无平方因子 $k$-循环下界 | 任意无平方因子 $k$-循环（ $k \ge 2$ ）满足 $\sum_{p \mid \prod n_i} \frac{1}{p} > \frac{k}{\lfloor k / 2 \rfloor} \ge 2$ （相邻元素互素，每个素数至多整除 $\lfloor k / 2 \rfloor$ 项）。故 $\lvert S \rvert \ge 59$ ；特别地 $k = 3$ 时 $\sum \frac{1}{p} > 3$ ，需至少 $361{,}139$ 个素数（至 $5{,}195{,}977$ ）， $\max n_i > 10^{750{,}000}$ | 纸面已证；Lean 待形式化 |
| **L0.11** | 完全加性守恒 | 对任意完全加性函数 $f : \mathbb{N}^+ \to \mathbb{R}$ ，沿任意非平凡 $k$-循环有 $\sum_{i=0}^{k-1} f(B(n_i)) = \sum_{i=0}^{k-1} f(\operatorname{rad}(n_i))$ 。特例： $f = \log$ 得 $\prod L(n_i) = 1$ ； $f = \Omega$ 得 $\sum \Omega(B(n_i)) = \sum \omega(n_i)$ ； $f = L$ 得 $\sum L(B(n_i)) = \sum L(\operatorname{rad}(n_i))$ ； $f = v_p$ 得 $\sum v_p(B(n_i)) = \lvert \lbrace i : p \mid n_i \rbrace \rvert$ | 纸面已证；Lean 待形式化 |
| **L0.12** | 加强版 $k$-循环 AM-GM（[`proofs.md`](notes/proofs.md) 定理 4.3(3)） | 记 $E_p = \min(p - 1, k - 1)$ ，则 $\sum_{p \in S} \frac{E_p}{p} > 2$ （因长为 $\ell_j = e_j + 1$ 的下降段之和为 $\ell_j e_j / 2 \le \ell_j E_p / 2$ ）。 $k = 3$ 时得 $\frac{1}{2} I_{2 \in S} + \sum_{p \in S, \thinspace p \ge 3} \frac{2}{p} > 2$ （其中 $I_{2 \in S} \in \lbrace 0, 1 \rbrace$ 为指示函数），推出 $S$ 至少含 4 个奇素数 | 纸面已证；Lean 待形式化 |
| **L0.13** | 无 $\omega \le 2$ 循环与三素数子导数排除（[`proofs.md`](notes/proofs.md) 定理 7.2 与推论 7.3） | **不存在所有元素均满足 $\omega(n_i) \le 2$ 的非平凡循环。** 证明通过“不交前驱配对”：每个上升步 $n_i = x^\alpha y$ （ $L(n_i) > 1$ ）均迫使 $L(n_{i-1}) < 1$ 且 $L(n_{i-1}) L(n_i) < 0.9 < 1$ ，与 $\prod L(n_i) = 1$ 矛盾。**推论**：对任意三个素数 $S = \lbrace p, q, r \rbrace$ ， $D_S$ 无非平凡循环，故任意非平凡循环必有 $\lvert S \rvert \ge 4$ 且 $\max_i \omega(n_i) \ge 3$ | ✅ 纸面已证；Lean 待形式化 |

**L0.9 证明要点**：记素数阶乘 $P_r = \prod_{i=1}^{r} p_i$ 。由 L0.7 与 L0.8 得 $\sum_{p \mid nm} \frac{1}{p} = L(n) + L(m) > 2$ 。前 58 个素数（至 271）倒数和为 $1.99874\dots < 2$ ，前 59 个（至 277）为 $2.00235\dots > 2$ ，故 $\omega(nm) \ge 59$ 且 $nm \ge P_{59} \approx 8.7715 \times 10^{112}$ ，从而 $\max(n, m) > \sqrt{P_{59}} \approx 2.962 \times 10^{56}$ 。对较小元 $n = \min(n, m)$ ，若 $n < P_{35} \approx 1.492 \times 10^{57}$ （第 35 个素数为 149），则 $\omega(n) \le 34$ ， $L(n) \le \sum_{i=1}^{34} \frac{1}{p_i} < 1.8798$ ，故 $1.8798 \thinspace n^2 > nm \ge P_{59}$ ，推出 $n > \sqrt{P_{59} / 1.8798} \approx 2.1601 \times 10^{56}$ 。

---

## 2. 正向证明蓝图（从 `no_nontrivial_cycles` 反推整理）

从目标定理 `no_nontrivial_cycles` 出发做反推：先把全部无条件可证的结构剥离为**约化循环不变量（C1）–（C4）**，再找出四组互不相同的**最小充分“闭环桥”（Bridge A / B / C / D）**——只要假设其中任意一组，即可零逻辑漏洞地推出 `no_nontrivial_cycles`。将该反推过程反转，即得下面的五阶段正向证明蓝图：

```mermaid
flowchart LR
    S1["阶段 1: 基础微积分与不动点 (L0.1-L0.2, Lean 已证)"]
    S2["阶段 2: 主归约引擎 ReducedCycle (L0.3-L0.7, L0.11-L0.13 -> C1-C4)"]
    S3["阶段 3: 无条件部分排除 (omega<=2 与 |S|<=3, 2-循环>10^56, 47-光滑, 最小元>10^9)"]
    BA["闭环桥 A: 按周期拆解 (A1 + A2 + A3)"]
    BB["闭环桥 B: 按支撑或 omega 归纳 (B1 已证 + B2)"]
    BC["闭环桥 C: 局部块配对或分离势函数 (C1)"]
    BD["闭环桥 D: 上下界夹逼 (D1 + D2)"]
    END["阶段 5: theorem no_nontrivial_cycles"]

    S1 --> S2
    S2 --> S3
    S2 --> BA --> END
    S2 --> BB --> END
    S2 --> BC --> END
    S2 --> BD --> END
    S3 -.->|"提供基础情形与规模下界"| BA
    S3 -.->|"B1 (omega<=2, |S|<=3) 已证"| BB
    S3 -.->|"omega<=2 已实现 2 步前驱配对"| BC
    S3 -.->|"D1 (k=2, 无平方因子, 47-光滑, 10^9)"| BD
```

### 阶段 1 — 基础微积分与不动点（✅ Lean 已证）
在 [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean) 中已完整证明 `arithDeriv_zero`、`arithDeriv_one`、`arithDeriv_prime`、`arithDeriv_mul`、`arithDeriv_prime_pow`、`arithDeriv_prime_pow_self` 与 `arithDeriv_eq_self_iff`。

### 阶段 2 — 主归约引擎（`ReducedCycle`）（✅ 纸面已证，见 [`notes/proofs.md`](notes/proofs.md) 第 8 节定理 8.1；Lean 待做）
仅由阶段 1 与 Layer 0（L0.3–L0.7、L0.11–L0.13）无条件证明：若 `no_nontrivial_cycles` 不成立，则必存在一条**约化循环** $(n_0, \dots, n_{k-1})$ （ $k \ge 2$ ），其有限素数支撑集 $S = \bigcup_{i=0}^{k-1} \operatorname{supp}(n_i)$ 满足全部四条不变量：

* **(C1) 赋值封顶与确定性步降**：对所有 $i, p$ ，有 $0 \le v_p(n_i) \le \min(p - 1, k - 1)$ ，当 $v_p(n_i) > 0$ 时 $v_p(n_{i+1}) = v_p(n_i) - 1$ ，且 $\gcd(n_0, \dots, n_{k-1}) = 1$ 。
* **(C2) 根基-余部互素分解**：记 $n_i = u_i \operatorname{rad}(n_i)$ ，则 $n_{i+1} = u_i B_i$ ，其中 $B_i = \operatorname{rad}(n_i) L(n_i) \in \mathbb{N}$ 且 $\gcd(B_i, n_i) = 1$ 。
* **(C3) 有限支撑闭环与真子集限制**：由 L0.13 必有 $\lvert S \rvert \ge 4$ 且 $\max_i \omega(n_i) \ge 3$ ；对每个 $i$ 均有 $\operatorname{supp}(n_i) \subsetneq S$ 且 $\operatorname{supp}(B_i) \subseteq S \setminus \operatorname{supp}(n_i)$ （每一步均为有限盒 $\mathcal{B}_S$ 内的 $S$-unit 转移；计算结果进一步表明 $\max S \ge 53$ 且 $\min_i n_i > 10^9$ ）。
* **(C4) 完全加性守恒与加权 AM-GM**：对任意完全加性函数 $f : \mathbb{N}^+ \to \mathbb{R}$ ，有 $\sum_{i=0}^{k-1} f(B_i) = \sum_{i=0}^{k-1} f(\operatorname{rad}(n_i))$ （从而 $\prod L(n_i) = 1$ 、 $\sum L(n_i) > k$ 、 $\sum \Omega(B_i) = \sum \omega(n_i)$ 、 $\sum v_p(B_i) = \lvert \lbrace i : p \mid n_i \rbrace \rvert$ ），并且 $\sum_{p \in S} \frac{\min(p - 1, k - 1)}{p} > 2$ （L0.12）。

### 阶段 3 — 无条件部分排除（已证或已计算验证）
直接由阶段 2 可推出：
1. **有界 $\omega$ 与小支撑基底（`B1`）**：不存在所有元素满足 $\omega(n_i) \le 2$ 的 `ReducedCycle`，从而不存在 $\lvert S \rvert \le 3$ 的 `ReducedCycle`（L0.13，见 [`notes/proofs.md`](notes/proofs.md) 第 7 节）。
2. **2-循环刻画与规模下界**： $k = 2 \iff$ 不交素数集版 Conjecture 4（L0.8），必有 $\lvert S \rvert \ge 59$ 且 $\min(n, m) > 2.1601 \times 10^{56}$ （L0.9）；当较大元为半素数 $m = 2 q_2$ 时，更强制 $n > 10^{4586}$ （至少 $1{,}300$ 个奇素数至 $10{,}663$ ）。
3. **无平方因子 $k$-循环下界**：任意无平方因子 `ReducedCycle` 满足 $\sum_{p \in S} \frac{1}{p} > \frac{k}{\lfloor k / 2 \rfloor} \ge 2$ （L0.10），故所有 $k \ge 2$ 至少涉及 59 个素数， $k = 3$ 至少涉及 $361{,}139$ 个素数。
4. **已验证的计算排除**（[`notes/computations.md`](notes/computations.md)）：
   - 最小元 $\le 10^9$ 的非平凡循环不存在（0 条未决轨道，最长仅 8 步； $[10^9, 10^{11})$ 运行中）。
   - 所有元素均为 47-光滑数的非平凡循环不存在（CRT 光滑盒枚举覆盖 $6.15 \times 10^{17}$ 个状态、 $9.91 \times 10^6$ 条边，最长路径 7），故任意循环必含 $\ge 53$ 的素因子。

### 阶段 4 — 四座最小充分闭环桥（任破其一即可完证）

下列每座桥都是一组**逻辑上完备的充分引理**：配合阶段 2，只要证完其中任意一座桥的全部核心引理，即可立刻推出 `no_nontrivial_cycles`。

| 闭环桥 | 充分核心引理（假设这些引理 $\implies$ `no_nontrivial_cycles`） | 闭环论证机制 | 对应路线 |
| --- | --- | --- | --- |
| **桥 A：按周期拆解** | **A1**（Conjecture 4）：不交素数集 $P, Q$ 无 $(\sum_P \frac{1}{p})(\sum_Q \frac{1}{q}) = 1$ 的解。<br>**A2**（无平方因子 $k \ge 3$ ）：不存在全无平方因子的 $k \ge 3$ `ReducedCycle`。<br>**A3**（含高次幂 $k \ge 3$ ）：不存在满足 $\max_{i, p} v_p(n_i) \ge 2$ 的 $k \ge 3$ `ReducedCycle`。 | 对周期分 $k = 2$ （L0.8 + A1）与 $k \ge 3$ ，后者再按是否无平方因子分 A2 / A3 导出矛盾。 | 路线 2 与 3 |
| **桥 B：按支撑或 $\omega$ 归纳** | **B1**（✅ 纸面已证）：不存在 $\omega(n_i) \le 2$ 的 `ReducedCycle`（故无 $\lvert S \rvert \le 3$ ）。<br>**B2**（支撑缩减 / $\mathcal{B}_S$ 无环性）：要么任意 $\lvert S \rvert \ge 4$ 的 `ReducedCycle` 可诱导出严格更小 $S'$ （ $\lvert S' \rvert < \lvert S \rvert$ ）上的循环，要么直接证明满足 (C1)–(C4) 的 $S$-unit 转移闭环不存在。 | 对有限支撑大小 $\lvert S \rvert$ （或 $\max_i \omega(n_i)$ ）做强归纳；B1 给出基底 $\lvert S \rvert \le 3$ ，B2 闭合归纳步。 | 路线 1 |
| **桥 C：局部块配对 / 分离势函数** | **C1**（块下降或循环分离不变量）：要么每个上升步 $L(n_i) > 1$ 都能被互不相交的局部块覆盖且每块满足 $\prod_{\text{block}} L < 1$ （推广定理 7.2 的 2 步前驱配对 $L(n_{i-1}) L(n_i) < 1$ ），**要么**存在 $\Phi : \mathcal{R} \to G$ （有序群或交换群）使任意 `ReducedCycle` 上 $\sum_{i=0}^{k-1} (\Phi(n_{i+1}) - \Phi(n_i)) \ne 0$ 。 | 不交局部块乘积 $< 1$ 直接矛盾于 $\prod L(n_i) = 1$ ；一般 $\Phi$ 矛盾于沿循环的伸缩和 $= 0$ 。 | 路线 1、4 与 5 |
| **桥 D：上下界数量夹逼** | **D1**（规模下界）：每个 `ReducedCycle` 满足 $\max_i n_i > F(k)$ 或 $\lvert S \rvert > G(k)$ （ $k = 2$ 与无平方因子情形已有）。<br>**D2**（匹配上界）：每个 `ReducedCycle` 满足 $\max_i n_i \le H(k) < F(k)$ 或 $\lvert S \rvert \le M(k) < G(k)$ （或一致上界 $\lvert S \rvert \le M_0$ 归约为有限计算）。 | 直接由 $F(k) < \max_i n_i \le H(k) < F(k)$ 或 $G(k) < \lvert S \rvert \le M(k) < G(k)$ 导出矛盾。 | 路线 2、3 与 6 |

### 阶段 5 — Lean 4 最终组装接口
在 Lean 4 中，即使核心引理尚未攻破，也可以先把每座桥形式化为零 `sorry` 的归约定理：

```lean
theorem no_nontrivial_cycles_of_bridgeA (hA1 : ...) (hA2 : ...) (hA3 : ...) :
    ∀ n k, 0 < k → arithDeriv^[k] n = n → arithDeriv n = n
theorem no_nontrivial_cycles_of_bridgeB (hB2 : ...) : ...
theorem no_nontrivial_cycles_of_bridgeC (hC1 : ...) : ...
```

这样既能让所有逻辑归约得到机器检验，又能把真正的开放数学难题精准隔离成清晰接口。

---

## 3. 六条发散攻关路线

下面六条路线从不同数学方向独立切入，大致按**近期可推进程度**由高到低排列。

```mermaid
flowchart TD
    L0["第 0 层: U-A 定理 4,5,6 + L(n) + 满支撑排除 + AM-GM"]
    L0 --> T1["路线 1: 子导数 D_S 与有界 omega 阶梯"]
    L0 --> T2["路线 2: 2-循环与素数倒数埃及分数 (Conj. 4)"]
    L0 --> T3["路线 3: p-adic 赋值自动机与 k>=3 进位刚性"]
    L0 --> T4["路线 4: 全局势函数、块配对与 S-unit 几何"]
    L0 --> T5["路线 5: 有理数、函数域与 p-adic 类比迁移"]
    L0 --> T6["路线 6: 混合计算验证与 Lean 证书化"]
    T1 --> FULL["目标: no_nontrivial_cycles"]
    T2 --> FULL
    T3 --> FULL
    T4 --> FULL
    T5 -.->|"精准隔离阿基米德进位机制"| T4
    T6 -.->|"提供反例边界与经验数据"| T1
    T6 -.->|"提供反例边界与经验数据"| T2
    T6 -.->|"提供反例边界与经验数据"| T3
```

---

### 路线 1 — 子导数 $D_S$ 与有界 $\omega$ 归纳阶梯

**核心归约**：对任意有限素数集 $S$ ，定义算术子导数（Haukkanen–Merikoski–Tossavainen，2019）：

$$
D_S(n) = n \sum_{p \in S} \frac{v_p(n)}{p}.
$$

把 $n$ 写作 $n = s \cdot m$ （ $s$ 为 $S$-光滑数， $\gcd(m, \prod_{p \in S} p) = 1$ ），则 $D_S(sm) = D_S(s)m$ 。由此：
- 非 $S$ 部分 $m$ 沿轨道按整除关系单调不减（ $m(n) \mid m(D_S(n))$ ），故任何 $D_S$ 循环中 $m$ 必为常数；
- 一旦对某个 $r \in S$ 有 $r^r \mid n$ ，则 $D_S(n) = r^r(u + D_S(u)) \ge n$ ，轨道单调不减（停在不动点 $c \cdot r^r$ 或趋于 $\infty$ ，不可能形成长循环）；
- 因此，**完整导数 $D$ 的任意非平凡循环，恰好就是某个有限素数集 $S$ 的子导数 $D_S$ 在有限盒** $\mathcal{B}(S) = \lbrace s : s \mid \prod_{p \in S} p^{p-1} \rbrace$ **内的循环**，反之亦然。

**推进阶梯**：
1. **$\lvert S \rvert = 1$（✅ 已证 — Emmons & Xiao 2022）**：完整三分律（终归于 0、不动点 $c \cdot p^p$ 或趋于 $\infty$ ）。
2. **$\lvert S \rvert = 2$（✅ 已证 — 初等）**：
   - 5 行无循环证明：由满支撑排除引理（L0.6）， $\mathcal{B}_{\lbrace q, p \rbrace}$ 内循环的每个元素都只能是纯素数幂 $r^e$ （ $1 \le e < r$ ），而 $D_S(r^e) = e r^{e-1} < r^e$ 严格递减，矛盾。
   - 完整三分律：对 $q < p$ ，在 $\mathcal{B}_{\lbrace q, p \rbrace}$ 内每一步要么进入单调区 $q^q \mid n$ ，要么使字典序 $(v_p(n), v_q(n))$ 严格下降。
3. **$\lvert S \rvert = 3$ 以及全部 $\omega(n_i) \le 2$ 循环（✅ 纸面已证 — [`notes/proofs.md`](notes/proofs.md) 定理 7.2 与推论 7.3）**：
   - 定理 7.2：任何上升步 $n_i$ （ $L(n_i) > 1$ ）必形如 $x^\alpha y$ （ $y < x$ ， $\alpha \ge 2$ ），其前驱 $n_{i-1}$ 仅有两种可能：**(A)** $y^2 w$ （ $2w + y = x^\alpha$ ）或 **(B)** $z w$ （ $z + w = x^\alpha y$ ）。两种情形均有 $L(n_{i-1}) < 1$ （各上升步配出的对互不相交）且 $L(n_{i-1}) L(n_i) < 0.9 < 1$ ，矛盾于 $\prod L(n_i) = 1$ 。
   - 推论 7.3：由 L0.6， $\mathcal{B}_{\lbrace p, q, r \rbrace}$ 内任何循环都满足 $\omega(n_i) \le 2$ ，故**不存在只使用至多 3 个素数的非平凡循环**。
4. **$\omega(n_i) \le 3$ 与 $\lvert S \rvert = 4$（当前最活跃前沿）**：
   - 由 L0.6，排除所有 $\omega(n_i) \le 3$ 的循环即可立刻推得 $\lvert S \rvert = 4$ 无非平凡循环。
   - 关键难点： $\omega = 3$ 的元素可以形如 $x^\alpha y z$ 或 $x^\alpha y^\beta z$ ，上升步形状变多且可能出现连续上升步；核心在于检验 2 步或 3 步的推广局部块配对是否仍能保证 $\prod_{\text{block}} L < 1$ 。
5. **一般 $\lvert S \rvert$（通往完整 Conjecture 3）**：
   - 寻找对 $\lvert S \rvert$ 或 $\max_i \omega(n_i)$ 一致的块配对摊还界，或利用 $\mathcal{B}(S)$ 上 $S$-unit 方程组 $\sum_{p \in T} v_p \frac{\prod_{q \in T} q}{p} \in \langle S \setminus T \rangle$ （ $T = \operatorname{supp}(s) \subsetneq S$ ）的全局障碍。

| 维度 | 评估 |
| --- | --- |
| **近期可行性** | $\lvert S \rvert = 1, 2, 3$ 及全部 $\omega \le 2$ 已纸面完成； $\omega \le 3$ / $\lvert S \rvert = 4$ 具有**中高可行性**。 |
| **完整证明可行性** | **中偏低**。把定理 7.2 的块配对思路推广到任意 $\omega$ 是一条极具潜力的原创新方向，但连续上升步会让不交块构造随 $\omega$ 增长而变复杂。 |
| **主要失败模式** | 若找不到对 $\omega$ 一致的摊还势函数，上升步形态会随 $\omega \ge 4$ 发生组合爆炸。 |

---

### 路线 2 — 2-循环与素数倒数埃及分数（Conjecture 4）

攻克 Conjecture 3 必须先解决 $k = 2$ ，由 L0.8 它严格等价于证明：对任意不交的非空有限素数集 $P, Q$ ，

$$
\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) \ne 1.
$$

**具体工具与子目标**：
1. **奇偶性与小素数约束（已证，见 [`proofs.md`](notes/proofs.md) 命题 5.4）**：
   - 设 $n = \prod_{p \in P} p < m = \prod_{q \in Q} q$ （于是 $L(n) > 1 > L(m)$ ）。
   - 若 $2 \mid n$ ，则 $2 \nmid m$ 且 $m' \equiv \lvert Q \rvert \pmod{2}$ ，故 $\lvert Q \rvert$ 必为偶数（ $\ge 2$ ）。
   - 若 $2 \nmid n$ ，因前 8 个奇素数 $3, \dots, 23$ 的倒数和 $\approx 0.99896 < 1$ ，必有 $\lvert P \rvert \ge 9$ ；若同时 $2 \mid m$ ，则 $\lvert P \rvert$ 须为偶数，故 $\lvert P \rvert \ge 10$ 。
2. **固定 $\lvert Q \rvert = s$ 的排除（与 Giuga / Primary Pseudoperfect 数同构）**：
   - 当 $s = 2$ （ $m = q_1 q_2$ ， $q_1 < q_2$ ）时， $n = q_1 + q_2$ 且 $n' = q_1 q_2 = q_1 n - q_1^2$ ，即 $\sum_{p \mid n} \frac{1}{p} + \frac{q_1^2}{n} = q_1$ （ $q_1 \nmid n$ ），逐素数满足 $\frac{n}{p} \equiv -q_1^2 \pmod{p}$ （ $\forall p \mid n$ ）。

   - 特别地（[`proofs.md`](notes/proofs.md) 命题 5.5）：若 $q_1 = 2$ ，则 $n$ 为奇数且 $L(n) = 2 - 4/n > 1.99$ ，需要至少 $1{,}300$ 个奇素数（至 $10{,}663$ ），迫使 $n > 10^{4586}$ ；若 $q_1 \ge 3$ ，则 $L(n) > q_1 - 1 \ge 2$ （且不含 $q_1$ ），迫使 $n > \exp(10^9)$ 。
   - 这与 **Primary Pseudoperfect 数**（ $n/p \equiv -1 \pmod{p}$ ）及 **Giuga 数**（ $n/p \equiv +1 \pmod{p}$ ，Grau–Oller-Marcén 2012 刻画为 $n' = an + 1$ ）完全同构，可直接借鉴 Borwein–Borwein–Borwein–Girgensohn（1996）的递归同余分支定界。
   - 独立验算（[`scripts/compute/twocycle_search.py`](scripts/compute/twocycle_search.py)）确认 $\lvert P \rvert + \lvert Q \rvert \le 40$ 无解，与 $\omega(nm) \ge 59$ 一致。
3. **冲刺完整 Conjecture 4 的候选思路**：
   - **互反同余耦合**：2-循环同时满足两组同余 $m \equiv n/p \pmod{p}$ （ $\forall p \in P$ ）与 $n \equiv m/q \pmod{q}$ （ $\forall q \in Q$ ），可检验二次互反律或乘法阶是否在模 4、模 8 上给出全局符号障碍。
   - **埃及分数结构刚性**：结合 $L(n) \le \log\log\log n + O(1)$ 与 $L(n) = m/n$ 分子无平方因子且倒数和恰好回到 $n/m$ 的双向约束。

| 维度 | 评估 |
| --- | --- |
| **近期可行性** | **极高**（L0.9 下界 $10^{56}$ 、奇偶定理、 $s = 2$ 下界 $10^{4586}$ 均已落实）。 |
| **完整证明可行性** | **低**。完整解决 Conjecture 4 的难度大致与 Agoh–Giuga 猜想或奇完全数同级。 |
| **主要失败模式** | 素数倒数和发散（ $\sim \ln\ln x$ ），纯规模不等式永远无法自行闭环，必须引入精确算术/同余障碍。 |

---

### 路线 3 — $p$-adic 赋值自动机与 $k \ge 3$ 的高阶进位障碍

对任意 $k$-循环，每个素数 $p$ 在 $\lbrace 0, 1, \dots, \min(p - 1, k - 1) \rbrace$ 上执行确定性游程自动机：
- 当 $v_p(n_i) > 0$ 时， $v_p(n_{i+1}) = v_p(n_i) - 1$ ；
- 当 $v_p(n_i) = 0$ 时， $v_p(n_{i+1}) = v_p(B(n_i))$ （唯有此时发生“跳跃”）。

**关键目标**：
1. **有界指数 $k$-循环**：当 $E = 1$ （无平方因子循环）时，L0.10 给出 $\sum_{p \in S} \frac{1}{p} > \frac{k}{\lfloor k / 2 \rfloor} \ge 2$ ；一般情形由 L0.12 有 $\sum_{p \in S} \frac{\min(p - 1, k - 1)}{p} > 2$ 。
2. **3-循环的精确因子守恒（Wieferich / Wolstenholme 式障碍）**：
   - 在 3-循环中，支撑集分为 $S = S_1 \sqcup S_2$ ，分别对应赋值模式 $(1, 0, 0)$ 与 $(2, 1, 0)$ 。
   - 设 $R_i = \prod_{p \in S_2^{(i)}} p$ （在 $n_{i+1}$ 中取 2 次方的素数之积），则 $R_i^2 \mid B(n_i)$ 。三步相乘得 $(R_0 R_1 R_2)^2 \mid B(n_0) B(n_1) B(n_2) = \operatorname{rad}(n_0)\operatorname{rad}(n_1)\operatorname{rad}(n_2) \cdot L(n_0) L(n_1) L(n_2) = \operatorname{rad}(n_0)\operatorname{rad}(n_1)\operatorname{rad}(n_2)$ 。

   - 因为 $\operatorname{rad}(n_0)\operatorname{rad}(n_1)\operatorname{rad}(n_2) = (R_0 R_1 R_2)^2 \prod_{p \in S_1} p$ ， $(R_0 R_1 R_2)^2$ 恰好精确约去，留下精确商关系 $\frac{B(n_0) B(n_1) B(n_2)}{(R_0 R_1 R_2)^2} = \prod_{p \in S_1} p$ ，把 $S_1$ 与 $S_2$ 牢牢锁死在一组互素分解方程里。

| 维度 | 评估 |
| --- | --- |
| **近期可行性** | **高**（无平方因子 $k$-循环下界、3-循环精确分解方程均清晰明确）。 |
| **完整证明可行性** | **中偏低**。刻画非常完整，但对无界 $k$ 与无界 $v_p$ 仍受制于高阶进位 $p^e \mid B(n_i)$ 的分布难题。 |

---

### 路线 4 — 全局势函数、块配对与 $S$-unit 几何

**理想情形**：在无 $p^p$ 区域 $\mathcal{R} = \lbrace n > 1 : \forall p, \quad v_p(n) < p \rbrace$ 上构造势函数 $\Phi$ ，使其单步严格下降，或沿任意约化循环满足 $\sum_{i=0}^{k-1} (\Phi(n_{i+1}) - \Phi(n_i)) \ne 0$ 。

**候选精化方向**：
1. **推广的局部块配对**：定理 7.2 实质上在 $\omega \le 2$ 上成功构造了 2 步块势 $\Delta \log n_{i-1} + \Delta \log n_i < 0$ 。下一步值得探索：是否能对每个上升步构造长度可控的局部块，使块内 $\sum \Delta \log n < 0$ 且块间重叠可摊还。
2. **根基加权势**： $\Phi_\alpha(n) = \log n - \alpha \log \operatorname{rad}(n) = \sum_{p \mid n} (v_p(n) - \alpha) \log p$ ，利用 $n = u \operatorname{rad}(n) \mapsto u B(n)$ 时余部 $u$ 守恒的特性，在 $\mathcal{B}_S$ 上数值筛选最优权函数 $w(p, v_p)$ 。
3. **量化子空间定理（ $S$-unit 方程）**：每一步转移都是长度至多 $\lvert S \rvert - 1$ 的非退化 $S$-unit 方程，借助 Evertse–Schlickewei–Schmidt 定量界有望检验是否能仅用 $\lvert S \rvert$ 一致约束循环周期 $k$ （不依赖 $S$ 中素数的大小）。

| 维度 | 评估 |
| --- | --- |
| **近期可行性** | **中等**（可在 $\mathcal{B}_S$ 上快速数值检验候选势函数与块配对策略）。 |
| **完整证明可行性** | **低（高回报）**。单步严格 Lyapunov 函数会一并解决 Conjecture 2（Collatz 级别），但只作用于循环的“平均/块不变量”可能严格弱于 Conjecture 2。 |

---

### 路线 5 — 有理数 $\mathbb{Q}$、函数域 $\mathbb{F}_q[t]$ 与 $p$-adic 类比迁移

1. **函数域 $\mathbb{F}_q[t]$**：对首一不可约多项式令 $D(P) = 1$ 并按 Leibniz 法则延拓，由于非阿基米德次数满足超度量三角不等式，只要 $D(f) \ne 0$ 必有 $\deg(D(f)) < \deg(f)$ 。因此 $\mathbb{F}_q[t]$ 上**平凡无非平凡循环也无发散轨道**（在 Lean 中极易形式化）。
2. **对 $\mathbb{Z}$ 的启示**：这精准定位了 Conjecture 3 全部难度的根源——**阿基米德进位**（在 $\mathbb{Z}$ 中将 $\omega(n)$ 个大小约 $n / p_i$ 的整数相加，当 $\sum v_p(n) / p > 1$ 时总和可以超过 $n$ ）。
3. **有理数 $\mathbb{Q}$ 与数域 / $p$-adic 域**（Barbeau 1961；Emmons–Xiao 等 2023）：局部化到单个素数 $p$ 消除了阿基米德进位，使赋值周期性可完整分类；两个局部化之间的全局耦合恰好就是路线 1 的 $\lvert S \rvert = 2 \to 3$ 。

---

### 路线 6 — 混合计算验证与 Lean 证书化

来自 [`notes/computations.md`](notes/computations.md) 与 [`scripts/`](scripts/) 的已达成计算里程碑：

1. **带 $p^p$ 发散剪枝的一般循环搜索（[`cyc.c`](scripts/compute/cyc.c)）**：
   - ✅ **已验证 $[1, 10^9)$**：**0 个非平凡循环，0 条未决轨道**（共迭代 $39{,}735{,}336$ 条轨道，其中 $1{,}260{,}194$ 条碰到 $p^p$ 发散；最长仅走 8 步，峰值 $4.6 \times 10^9$ ，单核 135 秒）。
   - 🚧 **进行中**： $[10^9, 10^{11})$ 。
2. **CRT 光滑盒 DAG 枚举（[`smooth_box_crt.py`](scripts/smooth_box_crt.py)）**：
   - 核心技巧：盒内每条边由支撑集 $A \subsetneq S$ 与 $T = B(n)$ 通过中国剩余定理 $e_p \equiv T (R / p)^{-1} \pmod{p}$ 唯一反解，跳过绝大部分盒内状态。
   - ✅ **已验证至 $X = 47$**（盒大小 $6.15 \times 10^{17}$ ，仅 $9{,}913{,}413$ 条有效边，最长路径 7，**0 个循环**，单线程 Python 352 秒）。
   - **已证实的计算推论**：任意长度的非平凡循环都必含至少一个 $\ge 53$ 的素因子。
3. **有界 $\omega$ 独立核验（[`omega2_cycles.py`](scripts/omega2_cycles.py)）**：
   - 核验了所有素数 $\le 3{,}000$ 上的 $\omega \le 2$ 状态（ $356{,}714$ 个有类内出边的状态，最长路径 10，**0 个循环**），与定理 7.2 完全一致。
   - **下一步计算目标**：编写 $\omega \le 3$ 转移探索脚本，摸清最长上升链与最坏局部块形态，直接服务于 $\omega \le 3$ 证明。
4. **Lean 4 证书化**：前 59 个素数倒数和（L0.9）、奇偶界与小支撑验证均可直接通过 `decide` / `norm_num` 在 Lean 4 中生成机检证明。

---

## 4. Lean 4 模块规划与迭代节奏

沿用本仓库“长证明按子文件拆入同一目录”的规范，规划 `LeanLab/A003415/` 目录如下：

```text
LeanLab/A003415/
├── ROADMAP.md                # 本文件（中文总路线图与进度批注）
├── ArithmeticDerivative.lean # 定义、#guard 校验、基础法则、不动点与主猜想
├── notes/                    # 纸面证明、计算记录与文献笔记
├── scripts/                  # C / Python 穷举与验证脚本
├── Valuations.lean           # Layer 0：U-A 定理 4 & 5、logAd : ℕ → ℚ、ReducedCycle (C1-C4) 与桥 A-D 接口
├── TwoCycles.lean            # 路线 2：2-循环 ⇔ Conjecture 4、奇偶性、ω(nm) ≥ 59、min(n,m) > 2.16e56
├── BoundedOmega.lean         # 路线 1：定理 7.2（前驱配对排除 ω ≤ 2）与推论 7.3（排除 |S| ≤ 3）
├── SquarefreeCycles.lean     # 路线 3：无平方因子 k-循环下界（≥ 59 素数；k=3 > 10^750000）
└── Subderivative.lean        # 路线 1：D_S 定义、Emmons-Xiao (|S|=1) 与 |S|=2 完整三分律
```

### 近期迭代顺序

1. **Sprint 1（基础微积分与不动点 — ✅ 已完成）**：已在 [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean) 中零 `sorry` 证完 `arithDeriv_prime`、`arithDeriv_mul`、`arithDeriv_prime_pow`、`arithDeriv_prime_pow_self` 与 `arithDeriv_eq_self_iff`。
2. **Sprint 2（`Valuations.lean` 与 `TwoCycles.lean`）**：形式化 U–Å 定理 4 & 5、有理数对数导数 `logAd : ℕ → ℚ`、`ReducedCycle`（C1–C4）与桥 A–D 零 `sorry` 归约接口，以及 L0.8、L0.9（ $10^{56}$ 下界）与 L0.12。
3. **Sprint 3（`BoundedOmega.lean` 与 `Subderivative.lean`）**：形式化满支撑排除引理（L0.6）、**定理 7.2**（无 $\omega \le 2$ 循环）、**推论 7.3**（无 $\lvert S \rvert \le 3$ 循环）以及 $\lvert S \rvert = 1, 2$ 三分律。
4. **Sprint 4（新前沿 — $\omega \le 3$ / $\lvert S \rvert = 4$ 与 `SquarefreeCycles.lean`）**：形式化 L0.10（无平方因子 $k$-循环下界），编写 $\omega \le 3$ 计算探索脚本检验推广块配对，并推进一般 3-循环的 $S_1 \sqcup S_2$ 分解分析。

---

## 5. 主要参考文献

* E. J. Barbeau, *Remarks on an arithmetic derivative*, Canad. Math. Bull. 4 (1961), 117–122.
* V. Ufnarovski and B. Åhlander, *How to differentiate a number*, J. Integer Seq. 6 (2003), Article 03.3.4.
* J. M. Grau and A. M. Oller-Marcén, *Giuga numbers and the arithmetic derivative*, J. Integer Seq. 15 (2012), Article 12.4.1 (arXiv:1103.2298).
* J. Kovič, *The arithmetic derivative and antiderivative*, J. Integer Seq. 15 (2012), Article 12.3.8.
* G. Balzarotti and P. P. Lava, *La derivata aritmetica*, Hoepli, 2013.
* P. Haukkanen, J. K. Merikoski, and T. Tossavainen, *Arithmetic subderivatives and Leibniz-additive functions*, Ann. Math. Inform. 50 (2019), 145–157.
* B. Emmons and X. Xiao, *The arithmetic partial derivative*, J. Integer Seq. 25 (2022), Article 22.4.7 (arXiv:2201.12453).
* B. Emmons, X. Xiao, et al., *A generalization of arithmetic derivative to* $p$-adic *fields and number fields*, arXiv:2307.04912 (2023).
* D. Borwein, J. M. Borwein, P. B. Borwein, and R. Girgensohn, *Giuga's conjecture on primality*, Amer. Math. Monthly 103 (1996), 40–50.
* W. Butske, L. M. Jaje, and D. R. Mayernik, *On the equation* $\sum_{p \mid N} 1/p + 1/N = 1$, *pseudoperfect numbers, and perfectly weighted graphs*, Math. Comp. 69 (2000), 407–420.

---

## 6. 进度批注（Progress Log）

> 每次对 A003415 的更新都应同步刷新上文进度表，并在本节末尾追加带日期的批注。

* **2026-12-17（`353800c`）**：在 [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean) 中完成 `arithDeriv_prime`、`arithDeriv_mul`、`arithDeriv_prime_pow`、`arithDeriv_prime_pow_self` 与 `arithDeriv_eq_self_iff` 的 Lean 4 证明，完成 **L0.1**、**L0.2** 与 **Sprint 1**。
* **2026-12-17（`d280223`、`32482ae`）**：建立多路线证明路线图（Layer 0 基础、六条攻关路线与 Lean 4 模块规划）并与 `353800c` 同步状态。
* **2026-12-17（`06c134b`）**：新增 **L0.11**（完全加性守恒 $\sum f(B_i) = \sum f(\operatorname{rad}(n_i))$ ）及**第 2 节反推转正向蓝图**，通过 `ReducedCycle`（C1–C4）提炼出四座最小充分闭环桥（A/B/C/D）；并在 $S = \lbrace 2, 3, 5, 7, 11, 13 \rbrace$ 上数值证伪了“ $\max S \mid n$ 时必有 $B(n) < \operatorname{rad}(n)$ ”的朴素局部猜想（反例 $n = 2 \cdot 13^{11} \mapsto 5 \cdot 7 \cdot 13^{10}$ ），确认桥 B / 路线 1 必须依赖全局闭环约束。
* **2026-12-17–18（PR #5 合并：`5be835f`、`5cd7f66`、`69a4e63`）**：并入 [`notes/`](notes/README.md) 与 [`scripts/`](scripts/) 中的重大理论与计算进展——纸面证明 **定理 7.2 与推论 7.3**（不交前驱配对排除全部 $\omega \le 2$ 循环与 $\lvert S \rvert \le 3$ 循环，前沿推进至 $\omega \le 3$ / $\lvert S \rvert = 4$ ）、加强 $k$-循环 AM-GM（L0.12）、补齐半素数 $q_1 = 2$ 下界 $n > 10^{4586}$ ；计算排除最小元 $\le 10^9$ 的一般循环（0 未决）及全部 47-光滑循环（CRT 枚举 $6.15 \times 10^{17}$ 状态，推得任意循环必含 $\ge 53$ 的素因子）。
* **2026-12-18（中文化与公式校验）**：将全部 5 份路线图统一改为中文，并按 GitHub GFM / MathJax 实测规范修复所有中文标点邻接 `$` 空格、表格竖线（统一用 `\lvert \dots \rvert`）、集合花括号（统一用 `\lbrace \dots \rbrace`）及转义符（去除 `\#`、`\,`、`\;`），经 GitHub Markdown API 实测全部公式零泄漏且正确编译。
* **2026-12-18（阶段 2 纸面证明）：** 在 [`notes/proofs.md`](notes/proofs.md) 第 8 节写出定理 8.1：从 `no_nontrivial_cycles` 的反例取最小周期，得到元素互不相同的约化循环，并逐条证明 (C0) 非退化、(C1)–(C4)，其中 (C2) 加上 $B_i \ge 2$，(C3) 写成 $\operatorname{supp}(B_i) = \operatorname{supp}(n_{i+1}) \setminus \operatorname{supp}(n_i)$。同时记录了桥 B 下一级（$\lvert S \rvert = 4$）的数值观察：L0.13 的“上升步配前驱”论证在 $\lvert S \rvert = 4$ 时失效，43-光滑盒中有反例 $3 \cdot 7^6 \to 5^2 \cdot 7^5$（两步 $L$ 都大于 1），所以 $\lvert S \rvert = 4$ 需要新的论证；在同一个 4 元素集内的轨道最长只有 5 步。
