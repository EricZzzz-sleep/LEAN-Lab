# 证明路线图：算术导数无非平凡循环（OEIS A003415）

**目标定理**（[`ArithmeticDerivative.lean`](ArithmeticDerivative.lean)）：

```lean
theorem no_nontrivial_cycles (n k : ℕ) (hk : 0 < k) (h : arithDeriv^[k] n = n) :
    arithDeriv n = n
```

这就是 Ufnarovski 与 Åhlander（2003）的 **Conjecture 3**：自然数上的算术导数映射 $n \mapsto n'$ 没有周期 $\ge 2$ 的循环轨道；其全部周期点恰好是不动点 $0$ 与 $p^p$ （ $p$ 为素数）。

配套中文纸面证明、计算记录与文献笔记见 [`notes/`](notes/README.md)（[`proofs.md`](notes/proofs.md)、[`computations.md`](notes/computations.md)、[`literature.md`](notes/literature.md)），计算脚本见 [`scripts/`](scripts/)。

> **阅读指南**：Conjecture 3（乃至 $k = 2$ 特例 Conjecture 4）仍是开放问题。本文档将**“闭环条件（假设什么就完证）”**与**“具体攻关路线”**彻底合并为一张端到端地图：
> 1. **公共主干（第 1 节）**：已证完的基础定理与主归约 `ReducedCycle`（所有路线从这里出发）。
> 2. **四条直通终点的主攻路线 A / B / C / D（第 2 节）**：**每条主路线自身就是一座完整的闭环桥**——走通任意一条即可严格证完 `no_nontrivial_cycles`。
> 3. **两条横向支撑引擎 S1 / S2（第 3 节）**：它们本身不直接完证主猜想，而是明确为 A / B / C / D 提供反例检验、结构直觉、计算下界与 Lean 证书。

---

## 0. 核心障碍诊断：为什么 Conjecture 3 至今开放？

记**对数算术导数**为完全加性的有理函数

$$
L(n) = \frac{n'}{n} = \sum_{p \mid n} \frac{v_p(n)}{p} \qquad (n \ge 1).
$$

将 $n$ 分解为根基与余部 $n = \operatorname{rad}(n) \cdot u$ （ $\operatorname{rad}(n) = \prod_{p \mid n} p$ ， $u = \prod_{p \mid n} p^{v_p(n) - 1}$ ），则

$$
n' = u \cdot B(n), \qquad B(n) := \operatorname{rad}(n) \cdot L(n) = \sum_{p \mid n} v_p(n) \frac{\operatorname{rad}(n)}{p} \in \mathbb{N}.
$$

当所有 $p \mid n$ 满足 $0 < v_p(n) < p$ 时，逐素数模 $p$ 有 $B(n) \equiv v_p(n) \thinspace \frac{\operatorname{rad}(n)}{p} \not\equiv 0 \pmod{p}$ ，故 $\gcd(B(n), n) = 1$ 。因此每一步迭代都把 $n$ 中每个素因子的幂次降 $1$ ，同时注入一个与 $n$ 完全互素的新因子 $B(n)$ 。

挡在完整证明面前的**两道本质障碍**：
1. **加性-乘性混合（素因子再生）**： $n \mapsto n'$ 取出分数和的分子 $B(n)$ 再将其素分解喂入下一步，跨越 $k$ 步追踪新素因子面临与 Agoh–Giuga 猜想、奇完全数及 Collatz 类系统同级的壁垒。
2. **$k = 2$ 与 $k \ge 3$ 的结构分叉**： $k = 2$ 彻底禁止高次素数幂，化为纯素数倒数埃及分数方程 $\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) = 1$ ，但 $\sum_{p \le x} \frac{1}{p} \sim \ln\ln x \to \infty$ 使纯不等式无法封顶； $k \ge 3$ 允许 $p^e$ （ $2 \le e < \min(p, k)$ ），很小的数也能达到 $L(n_i) > 1$ ，代价是前一步须满足高阶进位 $p^e \mid B(n_{i-1})$ 。

---

## 1. 公共主干：基础定理（Layer 0）与主归约（`ReducedCycle`）

所有四条主路线都建立在同一套**无条件已证**的公共主干上。

### 1.1 第 0 层基础定理（L0.1–L0.14，✅ 全部 Lean 4 零 `sorry` 证完）

| 编号 | 结论 | 数学陈述 | 当前状态 |
| --- | --- | --- | --- |
| **L0.1** | 基础微积分法则 | `0' = 0`、`1' = 0`、`p' = 1`、`(mn)' = m'n + mn'`、`(p^k)' = k p^(k-1)`、`(p^p)' = p^p` | ✅ Lean 已证（[`ArithmeticDerivative.lean`](ArithmeticDerivative.lean)） |
| **L0.2** | 不动点刻画（U–Å 定理 6） | $n' = n \iff n = 0 \lor \exists p \text{ prime}, \thinspace n = p^p$ | ✅ Lean 已证（[`ArithmeticDerivative.lean`](ArithmeticDerivative.lean)） |
| **L0.3** | $p^p$ 倍数发散（U–Å 定理 4） | $p^p \mid n \land n > p^p \implies n^{(k)} \ge n + k \to \infty$ 。故任意非平凡循环中 $v_p(n_i) < p$ | ✅ Lean 已证（[`Valuations.lean`](Valuations.lean)） |
| **L0.4** | 赋值下降（U–Å 定理 5） | $0 < v_p(n) < p \implies v_p(n') = v_p(n) - 1$ 。推论： $v_p(n_i) \le \min(p - 1, k - 1)$ 且 $\gcd(n_0, \dots, n_{k-1}) = 1$ | ✅ Lean 已证（[`Valuations.lean`](Valuations.lean)） |
| **L0.5** | 根基-余部互素分解 | 若 $\forall p \mid n, \quad v_p(n) < p$ ，则 $n' = u \cdot B(n)$ 且 $\gcd(B(n), n) = 1$ | ✅ Lean 已证（[`Valuations.lean`](Valuations.lean)） |
| **L0.6** | 满支撑排除引理 | 对 $\lvert S \rvert \ge 2$ ，若 $\operatorname{supp}(n) = S$ 且 $\forall p \in S, \quad v_p(n) < p$ ，则 $B(n) \ge \lvert S \rvert \ge 2$ 与 $\prod_{p \in S} p$ 互素，故 $n'$ 必含 $S$ 外素因子 | ✅ Lean 已证（[`Valuations.lean`](Valuations.lean)） |
| **L0.7** | 乘积守恒与 AM-GM | 沿任意非平凡 $k$-循环， $\prod_{i=0}^{k-1} L(n_i) = 1$ 且不全为 $1$ ，故 $\sum_{i=0}^{k-1} L(n_i) > k$ | ✅ Lean 已证（[`Valuations.lean`](Valuations.lean)） |
| **L0.8** | 2-循环 $\iff$ Conjecture 4 | $(n, m)$ 是非平凡 2-循环 $\iff$ $n, m$ 无平方因子、 $\gcd(n, m) = 1$ 且 $\left(\sum_{p \mid n} \frac{1}{p}\right)\left(\sum_{q \mid m} \frac{1}{q}\right) = 1$ | ✅ Lean 已证（[`TwoCycles.lean`](TwoCycles.lean)） |
| **L0.9** | 2-循环初等规模下界 | 任意 2-循环 $(n, m)$ 满足 $\omega(nm) \ge 59$ ， $nm \ge \prod_{p \le 277} p \approx 8.7715 \times 10^{112}$ ， $\max > 2.96 \times 10^{56}$ ， $\min > 2.16 \times 10^{56}$ | ✅ Lean 已证（[`TwoCycles.lean`](TwoCycles.lean)） |
| **L0.10** | 无平方因子 $k$-循环下界 | 任意无平方因子 $k$-循环（ $k \ge 2$ ）满足 $\sum_{p \in S} \frac{1}{p} > \frac{k}{\lfloor k / 2 \rfloor} \ge 2$ 。故 $\lvert S \rvert \ge 59$ 且 $\prod_{p \in S} p \ge \prod_{p \le 277} p$ ； $k = 3$ 满足 $\sum_{p \in S} \frac{1}{p} > 3$ （Lean 初等证得 $\lvert S \rvert \ge 336$ ，数值界为 $361{,}139$ 素数、 $\max n_i > 10^{750{,}000}$ ） | ✅ Lean 已证（[`SquarefreeCycles.lean`](SquarefreeCycles.lean)） |
| **L0.11** | 完全加性守恒 | 对任意完全加性函数 $f : \mathbb{N}^+ \to \mathbb{R}$ ，沿任意非平凡 $k$-循环有 $\sum_{i=0}^{k-1} f(B(n_i)) = \sum_{i=0}^{k-1} f(\operatorname{rad}(n_i))$ （特例 $f = \log, \Omega, L, v_p$ ） | ✅ Lean 已证（[`Valuations.lean`](Valuations.lean)） |
| **L0.12** | 加强版 $k$-循环 AM-GM（[`proofs.md`](notes/proofs.md) 定理 4.3(3)） | 记 $c_{\max}(p) = \max_i v_p(n_i) \le \min(p - 1, k - 1)$ ，则 $\sum_{p \in S} \frac{c_{\max}(p)}{p} > 2$ 。 $k = 3$ 时 $\frac{1}{2} I_{2 \in S} + \sum_{p \in S, \thinspace p \ge 3} \frac{2}{p} > 2$ ，推出 $S$ 至少含 4 个奇素数 | ✅ Lean 已证（[`Valuations.lean`](Valuations.lean)） |
| **L0.13** | 无 $\omega \le 2$ 循环与三素数排除（[`proofs.md`](notes/proofs.md) 定理 7.2 与推论 7.3） | 不存在所有元素满足 $\omega(n_i) \le 2$ 的非平凡循环（不交前驱配对 $L(n_{i-1}) L(n_i) < 0.9 < 1$ ）。推论：任意三素数子导数 $D_{\lbrace p, q, r \rbrace}$ 无非平凡循环，故 $\max_i \omega(n_i) \ge 3$ | ✅ Lean 已证（[`SmallSupport.lean`](SmallSupport.lean)） |
| **L0.14** | 四素数子导数无循环（[`proofs.md`](notes/proofs.md) 定理 7.7） | **对任意四个素数 $S = \lbrace p_1, p_2, p_3, p_4 \rbrace$ ，子导数 $D_S$ 无非平凡循环**（纯笔算完证：耦合收紧 AM-GM $\sum c_i / p_i > 2$ 与精确创造不等式推出 $p_2 \le 11$ ，逐案排除后仅剩 $(3, 5, 7, p_4)$ 的 $B_3 = 7^4$ 方程 $(5 e_3 + 3 e_5) p_4 = 2 \cdot 1193$ 无解）。故任意非平凡循环必有 $\lvert S \rvert \ge 5$ | ✅ Lean 已证（[`SmallSupport.lean`](SmallSupport.lean)） |

### 1.2 主归约定理：`ReducedCycle`（阶段 1 & 阶段 2 ✅ 全部 Lean 已证）

若 `no_nontrivial_cycles` 不成立，取最小周期即得元素两两互异的**约化循环** $(n_0, \dots, n_{k-1})$ （ $k \ge 2$ ），记支撑集 $S = \bigcup_{i=0}^{k-1} \operatorname{supp}(n_i)$ ，必同时满足以下五条（纸面证明见 [`notes/proofs.md`](notes/proofs.md) 第 8 节定理 8.1）：

* **(C0) 非退化**： $k \ge 2$ ， $n_0, \dots, n_{k-1}$ 两两互异，且每个 $n_i$ 均为合数（不含 $0, 1$ 及素数）。
* **(C1) 赋值封顶与步降**：对所有 $i, p$ 有 $0 \le v_p(n_i) \le \min(p - 1, k - 1)$ ； $v_p(n_i) > 0 \implies v_p(n_{i+1}) = v_p(n_i) - 1$ ； $\gcd(n_0, \dots, n_{k-1}) = 1$ 。
* **(C2) 根基-余部互素分解**： $n_i = u_i \operatorname{rad}(n_i)$ ， $n_{i+1} = u_i B_i$ ，其中 $B_i = \operatorname{rad}(n_i) L(n_i) \ge 2$ 且 $\gcd(B_i, n_i) = 1$ 。
* **(C3) 有限支撑闭环**： $\lvert S \rvert \ge 5$ （定理 7.7）且 $\max_i \omega(n_i) \ge 3$ （定理 7.2）；对每个 $i$ 有 $\operatorname{supp}(n_i) \subsetneq S$ 且 $\operatorname{supp}(B_i) = \operatorname{supp}(n_{i+1}) \setminus \operatorname{supp}(n_i) \subseteq S \setminus \operatorname{supp}(n_i)$ 。
* **(C4) 全局守恒**：对任意完全加性 $f : \mathbb{N}^+ \to \mathbb{R}$ 有 $\sum f(B_i) = \sum f(\operatorname{rad}(n_i))$ （包含 $\prod L(n_i) = 1$ 、 $\sum L(n_i) > k$ 、 $\sum \Omega(B_i) = \sum \omega(n_i)$ 、 $\sum v_p(B_i) = \lvert \lbrace i : p \mid n_i \rbrace \rvert$ ），且 $\sum_{p \in S} \frac{\min(p - 1, k - 1)}{p} > 2$ 。

---

## 2. 全景地图：四条直通终点的主攻路线（闭环桥 = 攻关路线）

从 `ReducedCycle` 出发，**四条主攻路线 A / B / C / D 分别对应四座逻辑上完备的闭环桥**——**只要走通任意一条，就能直接证完 `no_nontrivial_cycles`**；而两条横向支撑引擎（S1、S2）不单独完证，但明确标注了它们分别向哪条主路线输送弹药：

```mermaid
flowchart LR
    T1["阶段 1: 基础法则与不动点 (Lean 已证)"]
    T2["阶段 2: 主归约 ReducedCycle (C0-C4, Lean 已证)"]

    RA["主路线 A = 桥 A: 按周期拆解 (A1: k=2 + A2: k>=3 无平方因子 + A3: k>=3 含高次幂)"]
    RB["主路线 B = 桥 B: 按支撑或 omega 归纳 (B1: omega<=2 & |S|<=4 已证 -> B2: |S|>=5 归纳步)"]
    RC["主路线 C = 桥 C: 全局不变量 / 广义块下降 (C1a: 多步块摊还 或 C1b: 势函数/群不变量)"]
    RD["主路线 D = 桥 D: 上下界数量夹逼 (D1: 下界已有 -> D2: 匹配上界待破)"]

    S1["支撑引擎 S1: 结构类比 (F_q[t] / Q / p-adic)"]
    S2["支撑引擎 S2: 混合计算与 Lean 证书 (10^9, 47-光滑, 探索脚本)"]

    END["终点: theorem no_nontrivial_cycles"]

    T1 --> T2
    T2 --> RA --> END
    T2 --> RB --> END
    T2 --> RC --> END
    T2 --> RD --> END

    RB -.->|"定理 7.2 前驱配对即 C1a 雏形; 反例 3*7^6->5^2*7^5 倒逼 C1a 升级"| RC
    RA -.->|"A1/A2 的 10^56 与 361139 素数下界直接成为 D1"| RD
    S1 -.->|"定位阿基米德进位"| RC
    S1 -.->|"提供 |S|=1 基底"| RB
    S2 -.->|"47-光滑与 10^9 喂给 D1"| RD
    S2 -.->|"扫描 |S|=4 / omega<=3 检验块下降与势函数"| RB
    S2 -.->|"筛选候选势函数与最坏上升链"| RC
    S2 -.->|"2-循环精确验算"| RA
```

### 四条主路线总览对照（一眼看清“每条路通向哪里”）

| 主路线（= 闭环桥） | 完证所需全部条件（逻辑闭环） | 已经走到哪 | 当前卡点 / 下一具体目标 | 完整证明可行性 |
| --- | --- | --- | --- | --- |
| **主路线 A：按周期拆解** | **A1**（ $k = 2$ ，即 Conjecture 4） $\land$ **A2**（ $k \ge 3$ 无平方因子） $\land$ **A3**（ $k \ge 3$ 含 $v_p \ge 2$ ） | **A1**： $\lvert S \rvert \ge 59$ 、 $\min > 2.16 \times 10^{56}$ 、**精确模 4 / 模 3 定律**（定理 5.6–5.7）、半素数 $\omega(m) = 2$ 的 Giuga 同余与**统一巨下界 $\omega(n) \ge 1412, \thinspace n > 10^{5040}$**（定理 5.8、5.10）、三素数 $\omega(m) = 3$ 统一界 $\omega(n) \ge 67, \thinspace n > 10^{137}$ （奇三素数达 $\omega(n) \ge 535, \thinspace n > 10^{1647}$ ，定理 5.9），**全部 Lean 零 `sorry` 证完**。<br>**A2**： $\lvert S \rvert \ge 59$ （ $k = 3$ 需 $361{,}139$ 素数）。<br>**A3**：游程自动机、L0.12、3-循环精确商关系。 | **A1** 难度同级 Giuga 猜想（纯不等式封不了顶）；**A3** 缺对无界 $k$ 的高阶进位 $p^e \mid B_i$ 障碍。近期可推进：把 A1 的 Giuga 分支定界与模 8 / 模 $p$ 同余推向 $\omega(m) = 4$ 与 3-循环 $S_1 \sqcup S_2$ 。 | **低**（但子结论最扎实，适合做强下界） |
| **主路线 B：按 $\lvert S \rvert$ 或 $\omega$ 归纳** | **B1**（基底） $\land$ **B2**（归纳步： $\lvert S \rvert \ge 5$ 可缩减或所有 $\mathcal{B}(S)$ 无环） | **B1 已推到 $\omega \le 2$ 与全部 $\lvert S \rvert \le 4$**（定理 7.2、7.3、7.7 全部 Lean 零 `sorry` 证完）。同时 **No-Go 定理 C.4 & C.5** 严格证明：即使限定到 $\omega \le 3$ ，任意单步逐素数可加银行势能（含 $\alpha(\omega)$ 修正）也不存在。 | **新前沿聚焦 $\lvert S \rvert = 5$ 与 $\omega \le 3$ 的多步块 / 跨素数耦合不变量**：单纯 1 步可加势已被 62 边中继素数证书证伪，必须转向多步轨迹摊还（延续定理 7.2 / 7.7）或素数对耦合势。 | **近期中**（冲 $\lvert S \rvert = 5$ / 多步 $\omega \le 3$ ）；**长期中偏低** |
| **主路线 C：全局不变量 / 块下降** | **C1a**（广义局部块/摊还下降覆盖所有上升步） $\lor$ **C1b**（势函数 $\Phi$ 或群不变量打破伸缩和 / 守恒式 C4） | **四条精确整数 Farkas No-Go 定理全部 Lean 零 `sorry` 证完**（[`NoGoPotentials.lean`](NoGoPotentials.lean)）：C.1（全域完全加性，9 边）、C.3（全域任意 $\sum w(p, v_p)$ ，25 边）、**C.4（ $\omega \le 3$ 完全加性，7 边，素数 $\le 13$ ）**、**C.5（ $\omega \le 3$ 任意 $\alpha(\omega(n)) + \sum w(p, v_p)$ ，62 边，素数 $\le 5347$ ）**！ | 单步逐素数可加势能（即便加上任意 $\alpha(\omega(n))$ 并限制在 $\omega \le 3$ 内）已被**彻底封死**。路线 C 现仅剩两条真正活路：(1) 限制到 `indeg >= 1` 像集核心的多步块摊还；(2) 引入**跨素数耦合项** $w(p^a, q^b)$ 或群不变量。 | **低**（已彻底排除全部单步可加势） |
| **主路线 D：上下界夹逼** | **D1**（规模或 $\lvert S \rvert$ 下界） $\land$ **D2**（匹配上界，或统一上界 $\lvert S \rvert \le M_0$ 化为有限验证） | **D1 很强**： $k = 2$ 下界 $10^{56}$ 、无平方因子 $k = 3$ 达 $10^{750{,}000}$ 、一般循环 $\min > 10^9$ 且 $\max S \ge 53$ 。 | **D2 目前为零**：没有任何无条件上界。唯一可能入口是 $S$-unit 方程 / 量化子空间定理对周期 $k(\lvert S \rvert)$ 或 $\max n_i$ 的界。 | **极低**（除非在 D2 上有理论突破） |

---

### 主路线 A（= 桥 A）：按周期拆解之路

**逻辑闭环**：给定任意 `ReducedCycle`，按 $k = 2$ 与 $k \ge 3$ 分流，后者再按是否无平方因子分流，故 **`A1 ∧ A2 ∧ A3 ⇒ no_nontrivial_cycles`**。

1. **子目标 A1（ $k = 2$ ，即不交素数集版 Conjecture 4）**：
   - 由 L0.8 严格等价于证明 $\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) \ne 1$ （ $P \cap Q = \emptyset$ ）。
   - **已证进展（✅ 全部 Lean 零 `sorry` 证完：[`TwoCycles.lean`](TwoCycles.lean)、[`SquarefreeCycles.lean`](SquarefreeCycles.lean)、[`TwoCycleObstructions.lean`](TwoCycleObstructions.lean)）**：
     - 一般下界： $\omega(nm) \ge 59$ 、 $\min(n, m) > 2.1601 \times 10^{56}$ （L0.9）；奇偶约束（命题 5.4： $2 \mid n \implies 2 \mid \lvert Q \rvert$ ； $2 \nmid n \implies \lvert P \rvert \ge 9$ ； $2 \mid m \implies \lvert P \rvert \ge 10$ ）。
     - **精确模 4 定律（定理 5.6 `two_cycle_mod_four`）**：奇无平方因子数在 $\omega$ 为奇时满足 $n' \equiv \omega(n) \pmod{4}$ （与素因子无关！），故奇-奇 2-循环必有 $m \equiv \omega(n) \pmod{4}$ 且 $n \equiv \omega(m) \pmod{4}$ ；若 $2 \mid m$ 则 $\omega(n) + 2 b_3(n) \equiv 2 \pmod{4}$ 且 $n \equiv m/2 + 2(\omega(m) - 1) \pmod{4}$ 。
     - **精确模 3 定律（定理 5.7 `two_cycle_mod_three`）**：若 $3 \mid m$ ，则 $3 \nmid n$ ，且 $n$ 中模 3 余 1 与余 2 的素因子个数满足 $d_1(n) \equiv d_2(n) \pmod{3}$ 、 $n \equiv m/3 \pmod{3}$ 。
     - **半素数 $m = q_1 q_2$ （ $\omega(m) = 2$ ）与 Giuga 同余（定理 5.8、5.10）**：对任意 $p \mid n$ 严格满足 $p \mid (n/p + q_1^2)$ ；无论 $q_1 = 2$ （ $L(n) > 2 - 10^{-55}$ ）或 $q_1 \ge 3$ （ $2 \mid n$ 且 $L(n) > 5/2$ ），统一推出奇素因子倒数和 $> 1.99999$ ，经 Lean 内核 3 层分块筛 + 二进制快速幂严格证得 **$\omega(n) \ge 1412$ （奇半素数 $\ge 1413$ ）且 $n > 10^{5040}$**（刷新原 $q_1 = 2$ 的 $10^{4586}$ 下界！）。
     - **三素数 $m = q_1 q_2 q_3$ （ $\omega(m) = 3$ ，定理 5.9）**：无条件推出 **$\omega(n) \ge 67$ 且 $n > 10^{137}$**；若 $m$ 为奇三素数，则必有 $n$ 为奇、 $n \equiv 3 \pmod{4}$ 、 **$\omega(n) \ge 535$ 且 $n > 10^{1647}$**。
   - **推进抓手**：(i) 借鉴 Borwein 等人（1996）递归同余分支定界继续推进 $\omega(m) = 4$ ；(ii) 将模 4 / 模 3 定律推广到模 8 及互反同余组 $m \equiv n / p \pmod{p}$ 。
2. **子目标 A2（ $k \ge 3$ 全无平方因子循环）**：
   - **已证进展**：由 L0.10， $\sum_{p \in S} \frac{1}{p} > \frac{k}{\lfloor k / 2 \rfloor} \ge 2$ ，故所有 $k \ge 2$ 至少涉及 59 个素数； $k = 3$ 时三项两两互素， $\sum_{p \in S} \frac{1}{p} > 3$ 迫使至少 $361{,}139$ 个素数、 $\max n_i > 10^{750{,}000}$ 。
   - **推进抓手**：把 A1 的同余/埃及分数障碍推广到 $k$ 项循环互素链 $B_i = n_{i+1}$ 。
3. **子目标 A3（ $k \ge 3$ 含 $v_p(n_i) \ge 2$ 的循环）**：
   - **已证进展**：每个素数 $p$ 执行 $\lbrace 0, \dots, \min(p - 1, k - 1) \rbrace$ 上的确定性步降自动机，仅有 $0 \to e$ 跳跃需满足高阶同余 $p^e \mid B(n_i)$ ；L0.12 给出 $\sum_{p \in S} \frac{\min(p - 1, k - 1)}{p} > 2$ 。
   - **3-循环精确因子锁死**：将支撑集分为 $S = S_1 \sqcup S_2$ （模式 $(1, 0, 0)$ 与 $(2, 1, 0)$ ），令 $R_i = \prod_{p \in S_2^{(i)}} p$ ，由 $R_i^2 \mid B_i$ 与 $\prod L(n_i) = 1$ 得精确商恒等式 $\frac{B_0 B_1 B_2}{(R_0 R_1 R_2)^2} = \prod_{p \in S_1} p$ 。
   - **推进抓手**：先利用精确商恒等式尝试提升一般 $k = 3$ 的规模下界或排除小 $k$ ；难点在于 $k$ 无界时 $v_p$ 允许任意大。

---

### 主路线 B（= 桥 B）：按支撑集大小 / 素因子个数归纳之路

**逻辑闭环**：每个 `ReducedCycle` 的支撑集 $S$ 有限且落在有限盒 $\mathcal{B}(S) = \lbrace s : s \mid \prod_{p \in S} p^{p-1} \rbrace$ 内，等价于子导数 $D_S(n) = n \sum_{p \in S} \frac{v_p(n)}{p}$ 的循环。故对 $\lvert S \rvert$（或 $\max_i \omega(n_i)$ ）做强归纳，**`B1 (基底) ∧ B2 (归纳步 / 所有 B(S) 无环) ⇒ no_nontrivial_cycles`**。

1. **基底 B1（✅ 已推至全部 $\omega \le 2$ 与全部 $\lvert S \rvert \le 4$ ）**：
   - $\lvert S \rvert = 1$ ：Emmons & Xiao（2022）证完完整三分律。
   - $\lvert S \rvert = 2$ ：由满支撑排除引理（L0.6）5 行证完无循环，字典序 $(v_p, v_q)$ 证完三分律。
   - **$\omega(n_i) \le 2$ 与 $\lvert S \rvert = 3$（✅ 纸面已证，[`proofs.md`](notes/proofs.md) 定理 7.2 与推论 7.3）**：不交前驱配对 $L(n_{i-1}) L(n_i) < 0.9 < 1$ 导出矛盾。
   - **$\lvert S \rvert = 4$（✅ 纯笔算完全证明，[`proofs.md`](notes/proofs.md) 定理 7.7）**：将收紧版 AM-GM $\sum_{i=1}^4 c_i / p_i > 2$ 与命题 7.6(1) 的精确创造不等式 (2') 耦合，纯初等推出 $p_2 \le 11$ 并逐案排除全部情形（最后一组 $(3, 5, 7, p_4)$ 归约为 $(5 e_3 + 3 e_5) p_4 = 7^4 - 15 = 2 \cdot 1193$ 无解， $1193$ 为素数），零计算机穷举！
2. **当前前沿与归纳步 B2（从 $\lvert S \rvert = 5$ 与一般 $\omega \le 3$ 类起步）**：
   - **为何 $\lvert S \rvert = 4$ 的方法不能直接照搬到 $\lvert S \rvert = 5$**：当 $\lvert S \rvert = 4$ 时，前两个素数贡献 $(1 - 1/p_1) + (1 - 1/p_2) < 2$ ，迫使 $\frac{c_3}{p_3} + \frac{c_4}{p_4} > \frac{1}{p_1} + \frac{1}{p_2}$ ，从而把 $p_3$ 锁死在 $4 p_2$ 内；到了 $\lvert S \rvert = 5$ ，前三个素数之和即可 $> 2$ ，因此 $\lvert S \rvert = 5$ 与无固定 $S$ 限制的 $\omega \le 3$ 类必须引入路线 C 的**凸势能银行**或新的全局障碍。
   - **如何打通 $\lvert S \rvert = 5$ / $\omega \le 3$ 与一般 B2**：
     - 短期：由于 No-Go 定理 C.5 已证伪 $\omega \le 3$ 上的全部单步逐素数可加势能（含 $\alpha(\omega)$ 项），转向在 $\omega \le 3$ 与 $\lvert S \rvert = 5$ 上构造**两步/多步轨道摊还**或**跨素数对耦合势能 $w(p^a, q^b)$**；
     - 长期：寻找“支撑缩减引理”，或直接利用 $S$-unit 方程组 $\sum_{p \in T} v_p \frac{\prod_{q \in T} q}{p} \in \langle S \setminus T \rangle$ 证明对任意有限 $S$ 有限图 $G_S$ 无环。

---

### 主路线 C（= 桥 C）：全局不变量 / 广义块下降之路

**逻辑闭环**：不拆周期 $k$ 、不拆支撑 $\lvert S \rvert$ ，直接找到一个在所有 `ReducedCycle` 上无法闭合的全局量，**`C1a ∨ C1b ⇒ no_nontrivial_cycles`**。这是唯一有望**一次性统杀全猜想**的高回报路线，也与主路线 B 紧密共生（B 的具体小支撑情形是 C 的试验场）。

#### 已确立的精确 No-Go 定理与存活相变（[`potential_lp.py`](scripts/potential_lp.py)）

对三族逐素数可加的单步势函数 $\Phi(n) = \sum_{p \mid n} w(p, v_p(n))$ （ `linear`: $w(p, e) = c_p e$ ； `affine`: $w(p, e) = a_p + c_p e$ ； `bank`: 任意非线性 $w(p, e)$ ）在光滑盒 $\mathcal{B}(S)$ 上求解凸包最小范数对偶（Farkas 引理），已得到**完全无浮点误差的精确整数证书**与清晰相变图谱：

| 边集范围 | `linear`（完全加性） | `affine`（含 $\log n - \alpha \log \operatorname{rad}(n) + \beta \omega(n)$ ） | `bank`（任意 $\sum_{p \mid n} w(p, v_p(n))$ ） |
| --- | --- | --- | --- |
| **全部盒内边**（ $n \in \mathcal{R} \cap D^{-1}(\mathcal{R})$ ） | ❌ 不可行（ $X = 19$ ，9 边） | ❌ 不可行（ $X = 19$ ，16 边） | ❌ **不可行（ $X = 23$ ，精确 25 边证书）** |
| **入度 $\ge 1$ 核心边**（循环必经 $D(\mathcal{R})$ ） | ❌ **不可行（ $X = 19$ ，精确 9 边证书）** | ❌ 不可行（ $X = 37$ ，24 边） | ✅ **至 $X = 41$ 仍可行**（418 条边） |
| **$\omega \le 2$ 类内边** | ❌ 不可行（ $X = 37$ ，10 边） | ✅ **至 $X = 97$ 仍可行**（1,087 条边） | ✅ 至 $X = 43$ 可行 |
| **$\omega \le 3$ 类内边** | ❌ **不可行（ $X = 13$ ，精确 7 边证书 C.4）** | ❌ 不可行（ $X = 13$ ） | ❌ **不可行（中继素数 $\le 5347$ ，精确 62 边证书 C.5，同时封杀 $\alpha(\omega(n)) + \sum w(p, v_p)$ ；纯光滑盒因缺少 $7^6$ 构造而在 $X \le 127$ 呈假性可行！）** |

* **No-Go 定理 C.1（✅ Lean 已证：[`NoGoPotentials.lean`](NoGoPotentials.lean)）**：存在 9 个属于 19-光滑盒 `indeg >= 1` 核心的整数 $n_1, \dots, n_9$ 与正整数重数 $m = (48, 44, 31, 25, 22, 10, 9, 6, 5)$ （总和 200），满足精确乘积恒等式 $\prod_{j=1}^9 D(n_j)^{m_j} = \prod_{j=1}^9 n_j^{m_j}$ 。故**不存在**任何完全加性单步势函数（ `no_completely_additive_lyapunov` ）。
* **No-Go 定理 C.3（✅ Lean 已证：[`NoGoPotentials.lean`](NoGoPotentials.lean)）**：存在 23-光滑盒内 25 条边及正整数重数 $m_1, \dots, m_{25}$ （总和 $255{,}276$ ），使得对**每一个**素数幂 $(p, e)$ （ $1 \le e < p \le 23$ ），左端与右端的加权重数完全相等。故**不存在任何形式的逐素数可加单步势函数** $\Phi(n) = \sum_{p \mid n} w(p, v_p(n))$ 能在整个 $\mathcal{R} \cap D^{-1}(\mathcal{R})$ 上严格下降（ `no_prime_additive_lyapunov` ）。
* **No-Go 定理 C.4（✅ Lean 已证：[`NoGoPotentials.lean`](NoGoPotentials.lean)）**：存在仅含 7 条 $\omega \le 3$ 边（素数 $\le 13$ ，重数 $(10, 5, 4, 4, 3, 2, 1)$ ，总和 29）的精确证书，证明**即使限定在 $\omega(n), \omega(n') \le 3$ 上也不存在完全加性单步势函数**（ `no_completely_additive_lyapunov_omega_le_three` ）。
* **No-Go 定理 C.5（✅ Lean 已证：[`NoGoPotentials.lean`](NoGoPotentials.lean)）**：借助大中继素数制造高次素数幂（核心催化边 $3^2 \cdot 5^4 \cdot 5347 \mapsto 3 \cdot 5^3 \cdot 7^6$ ），存在 62 条 $\omega \in \lbrace 2, 3 \rbrace$ 的精确约化边（涉及 61 个素数幂、47 个素数 $\le 5347$ ，总重数 $463{,}899$ ，零空间维数为 1），同时精确平衡每一个素数幂 $(p, e)$ 与每一个 $\omega$ 指示器 $\mathbf{1}(\omega = k)$ （ $k = 1, 2, 3$ ）。由此严格证伪：**即使限定在 $\omega \le 3$ 类上，也不存在任何形如 $\Phi(n) = \alpha(\omega(n)) + \sum_{p \mid n} w(p, v_p(n))$ 的单步势函数**（ `no_bank_omega_lyapunov_omega_le_three` ）。这揭示了一个深刻教训：在光滑盒 $\mathcal{B}(X)$ （即便 $X = 127$ 、31,823 条边）中 $\omega \le 3$ 的 `bank` 之所以呈现“假性可行”，纯粹是因为盒内素数太小无法在 $B(n)$ 中构造 $7^6 = 117{,}649$ ；一旦允许中继素数 $5347$ 进入，单步可加势立即崩溃。

#### 基于相变图谱的两条存活子路径

1. **子路径 C1a（像集 $D(\mathcal{R})$ 核心区 + 多步轨迹块摊还）**：
   - 四个 No-Go 定理（C.1、C.3、C.4、C.5）共同指出：**任何单步逐素数可加势函数（无论全域还是 $\omega \le 3$ ）都会在允许伊甸园/大中继素数状态时崩溃**；唯一仍存活的 1 步可加区域是 `indeg >= 1` 像集核心（至 $X = 41$ 仍可行），而对一般 $\omega \le 3$ 必须改为**2 步以上连续轨道摊还**（因为 No-Go 定理 C.5 把 $5347$ 拆开配对到不同边上，真实轨道无法同时重组）。
   - **近期攻关目标**：检验 `indeg >= 1` 核心区在中继素数存在下是否也崩溃；同时将定理 7.2 / 7.7 的多步前驱/创造摊还推广到 $\omega \le 3$ 的连续 2–3 步块。
2. **子路径 C1b（突破逐素数可加性：跨素数耦合势 / 群不变量）**：
   - No-Go 定理 C.3 与 C.5 共同严格证明了：任何单步势函数（即便仅面向 $\omega \le 3$ ）**必须包含跨素数耦合项**（如素数对项 $w(p^a, q^b)$ 或显式依赖 $L(n)$ 的非线性项），或者转而寻找模同余 / 特征群不变量 $\chi : \mathcal{R} \to G$ 。

---

### 主路线 D（= 桥 D）：上下界数量夹逼之路

**逻辑闭环**：同时证明对任意 `ReducedCycle` 存在下界（D1： $\max_i n_i > F(k)$ 或 $\lvert S \rvert > G(k)$ ）与匹配上界（D2： $\max_i n_i \le H(k) < F(k)$ 或 $\lvert S \rvert \le M(k) < G(k)$ ），则 **`D1 ∧ D2 ⇒ no_nontrivial_cycles`**。

1. **下界 D1（已有扎实进展）**：
   - 来自主路线 A： $k = 2$ 有 $\lvert S \rvert \ge 59$ 、 $\min > 2.16 \times 10^{56}$ ；无平方因子 $k$-循环有 $\lvert S \rvert \ge 59$ （ $k = 3$ 达 $361{,}139$ ）。
   - 来自引擎 S2：一般循环 $\min_i n_i > 10^9$ 且 $\max S \ge 53$ （47-光滑排除）。
2. **上界 D2（目前最大空白）**：
   - 尚无任何无条件上界。唯一可见的理论工具是把每步转移写成非退化 $S$-unit 方程，尝试用 Evertse–Schlickewei–Schmidt 量化子空间定理给出仅依赖于 $\lvert S \rvert$ 的周期上界 $k \le K(\lvert S \rvert)$ （虽然仍不足以单独封顶 $\lvert S \rvert$ ，但可为路线 B 的有限盒分析提供全局周期控制）。

---

## 3. 两条横向支撑引擎（为 A / B / C / D 供血）

这两条工作线**不单独构成完证闭环**，但分别从“结构理解”和“数据/机检”两个维度直接加速主路线：

### 支撑引擎 S1 — 结构类比透镜（ $\mathbb{F}_q[t]$ / $\mathbb{Q}$ / $p$-adic）
* **供血给主路线 C（精准定位阿基米德进位）**：在多项式环 $\mathbb{F}_q[t]$ 上，令首一不可约多项式 $D(P) = 1$ 并按 Leibniz 延拓，超度量三角不等式强制 $\deg(D(f)) < \deg(f)$ （只要 $D(f) \ne 0$ ），因此 $\mathbb{F}_q[t]$ 上平凡无循环且无发散轨道。这说明 $\mathbb{Z}$ 上全部难度都源于**阿基米德加法进位**（ $\sum v_p / p > 1$ 时总和可超过 $n$ ），提示路线 C 的势函数必须直接刻画阿基米德进位与高次幂生成代价的平衡。
* **供血给主路线 B（局部基底与耦合模型）**：单素数 $p$-adic 局部化（Emmons–Xiao 2022 / 2023）消除了阿基米德进位并给出了 $\lvert S \rvert = 1$ 完整理论；双素数、三素数耦合恰好对应路线 B 的 $\lvert S \rvert = 2, 3, 4$ 阶梯。

### 支撑引擎 S2 — 混合计算验证与 Lean 证书化（[`notes/computations.md`](notes/computations.md)、[`scripts/`](scripts/)）
* **供血给主路线 D（推进一般下界 D1）**：
  - ✅ **一般循环 $[1, 10^9)$**（[`cyc.c`](scripts/compute/cyc.c)）：0 循环、0 未决轨道，最长仅 8 步（ $[10^9, 10^{11})$ 进行中）。
  - ✅ **CRT 光滑盒至 $X = 47$**（[`smooth_box_crt.py`](scripts/smooth_box_crt.py)，利用 $e_p \equiv T(R / p)^{-1} \pmod{p}$ ）：覆盖 $6.15 \times 10^{17}$ 状态、 $9.91 \times 10^6$ 条边，最长路径 7，0 循环 $\implies$ 任意循环必含 $\ge 53$ 的素因子。
* **供血给主路线 A（验证 2-循环常数与搜索）**：
  - ✅ [`two_cycle_bounds.py`](scripts/two_cycle_bounds.py) 精确有理数核验 $\prod_{p \le 277} p$ 、 $2.1601 \times 10^{56}$ 与 $10^{4586}$ ；[`twocycle_search.py`](scripts/compute/twocycle_search.py) 独立核验 $\lvert P \rvert + \lvert Q \rvert \le 40$ 无解。
* **供血给主路线 B & C（发现反例 + 筛选势函数）**：
  - ✅ [`omega2_cycles.py`](scripts/omega2_cycles.py) 核验素数 $\le 3{,}000$ 上 $\omega \le 2$ 无循环（最长路径 10）；43-光滑盒中发现 $3 \cdot 7^6 \to 5^2 \cdot 7^5$ 击穿 2 步配对。
  - ✅ [`potential_lp.py`](scripts/potential_lp.py) 跑完 $X \le 43$ 三族势函数 LP 与精确 Farkas 验证：输出 9 边 `linear`（核心区）与 25 边 `bank`（全盒）精确整数无解证书，并定位出 `indeg >= 1` 核心（至 $X = 41$ ）与 $\omega \le 3$ 类（至 $X = 43$ ）两大凸势能银行存活区。
  - **下一步脚本目标**：把 [`potential_lp.py`](scripts/potential_lp.py) 推进到 $X = 47$ 的 `indeg >= 1` 核心，并针对 $\omega \le 3$ 构造不含光滑盒限制的直接枚举与凸势拟合。

---

## 4. Lean 4 模块规划与迭代节奏

沿用本仓库“长证明按子文件拆入同一目录”的规范，将四条主路线清晰映射为独立模块：

```text
LeanLab/A003415/
├── ROADMAP.md                # 本文件（合并版总路线图与进度批注）
├── ArithmeticDerivative.lean # 阶段 1：定义、#guard、基础法则、不动点与主猜想（✅ 基础已证）
├── Valuations.lean           # 阶段 2（✅ 0 sorry）：U-A 定理 4 & 5、logAd : ℕ → ℚ、ReducedCycle (C0-C4)、L0.11 & L0.12
├── NoGoPotentials.lean       # 主路线 C（✅ 0 sorry）：精确整数 Farkas No-Go 定理 C.1、C.3、C.4 & C.5（含 ω ≤ 3）
├── TwoCycles.lean            # 主路线 A1（✅ 0 sorry）：2-循环 ⇔ Conjecture 4、ω(nm) ≥ 59、277# ≤ nm、min > 2.16e56
├── SquarefreeCycles.lean     # 主路线 A1/A2（✅ 0 sorry）：L0.10 无平方因子 k-循环下界、2-循环奇偶性与半素数归约
├── TwoCycleObstructions.lean # 主路线 A1（✅ 0 sorry）：精确模 4/模 3 定律、半素数 Giuga 同余与 10^5040 界、三素数 10^137/10^1647 界
├── Subderivative.lean        # 主路线 B1/S1（✅ 0 sorry）：D_S、Emmons-Xiao (|S|=1) 与 |S|=2 完整三分律及无循环
├── SmallSupport.lean         # 主路线 B1（✅ 0 sorry）：定理 7.2（无 ω ≤ 2 循环）、推论 7.3（|S| ≥ 4）、定理 7.7（|S| ≥ 5）
├── notes/                    # 纸面证明、计算记录与文献笔记
└── scripts/                  # C / Python 穷举与验证脚本
```

### 近期迭代顺序
1. **Sprint 1（✅ 已完成）**：[`ArithmeticDerivative.lean`](ArithmeticDerivative.lean) 基础法则与不动点定理（L0.1–L0.2）。
2. **Sprint 2（✅ 已完成，全部 0 `sorry`）**：[`Valuations.lean`](Valuations.lean)（L0.3–L0.7、L0.11–L0.12 与阶段 2 `ReducedCycle`）、[`NoGoPotentials.lean`](NoGoPotentials.lean)（路线 C 精确 No-Go 定理 C.1 & C.3）、[`TwoCycles.lean`](TwoCycles.lean)（L0.8–L0.9）、[`SmallSupport.lean`](SmallSupport.lean)（L0.13–L0.14：无 $\omega \le 2$ 循环与纯笔算 $\lvert S \rvert \ge 5$ ）。
3. **Sprint 3（✅ 已完成，全部 0 `sorry`）**：[`SquarefreeCycles.lean`](SquarefreeCycles.lean)（L0.10 无平方因子 $k$-循环下界 + 2-循环奇偶约束与半素数归约）与 [`Subderivative.lean`](Subderivative.lean)（算术子导数 $D_S$ 及 $\lvert S \rvert = 1, 2$ 完整三分律）。至此 **Layer 0（L0.1–L0.14）与阶段 2 全部完成 Lean 4 形式化**！
4. **Sprint 4（✅ 已完成，全部 0 `sorry`）**：主路线 C + A1 联合突破——[`NoGoPotentials.lean`](NoGoPotentials.lean) 新增 $\omega \le 3$ 精确 Farkas No-Go 定理 **C.4**（7 边线性）与 **C.5**（62 边任意 $\alpha(\omega) + \sum w(p, v_p)$ ）；新增 [`TwoCycleObstructions.lean`](TwoCycleObstructions.lean) 形式化 2-循环精确模 4 / 模 3 定律、半素数 Giuga 同余与统一巨下界（ $\omega(n) \ge 1412, \thinspace n > 10^{5040}$ ）及三素数统一界（ $\omega(n) \ge 67, \thinspace n > 10^{137}$ ；奇三素数 $\omega(n) \ge 535, \thinspace n > 10^{1647}$ ）。
5. **Sprint 5（下一步）**：面向 $\omega \le 3$ / $\lvert S \rvert = 5$ 的跨素数耦合势与多步轨道块摊还（路线 B2 + C1b），以及 3-循环 $S_1 \sqcup S_2$ 与 2-循环 $\omega(m) = 4$ / 模 8 深入分析（路线 A）。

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

* **2026-12-17（`353800c`）**：在 [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean) 中完成基础法则与不动点定理的 Lean 4 证明（**L0.1**、**L0.2**、**Sprint 1**）。
* **2026-12-17（`d280223`、`32482ae`、`06c134b`）**：建立路线图、新增完全加性守恒（L0.11）与反推闭环桥框架，并数值证伪“ $\max S \mid n$ 时 $B(n) < \operatorname{rad}(n)$ ”（反例 $n = 2 \cdot 13^{11} \mapsto 5 \cdot 7 \cdot 13^{10}$ ）。
* **2026-12-17–18（PR #5 合并：`5be835f`、`5cd7f66`、`69a4e63`）**：并入 [`notes/`](notes/README.md) 与 [`scripts/`](scripts/) ——纸面证明定理 7.2 与推论 7.3（排除 $\omega \le 2$ 与 $\lvert S \rvert \le 3$ ）、加强 $k$-循环 AM-GM（L0.12）、补齐 $q_1 = 2$ 下界 $n > 10^{4586}$ ；计算排除最小元 $\le 10^9$ 的循环及全部 47-光滑循环（ $\max S \ge 53$ ）。
* **2026-12-18（`6f7e246`）**：全部 5 份路线图中文化，并经 GitHub GFM API 实测修复所有 MathJax 渲染问题。
* **2026-12-18（PR #6 合并 `e371046` + 整合闭环桥与攻关路线）**：
  - 合并 PR #6（`26c5e6f`）：阶段 2 `ReducedCycle`（C0–C4，含 $B_i \ge 2$ 与 $\operatorname{supp}(B_i) = \operatorname{supp}(n_{i+1}) \setminus \operatorname{supp}(n_i)$ ）已在 [`notes/proofs.md`](notes/proofs.md) 第 8 节定理 8.1 完成纸面证明；并记录关键反例 $3 \cdot 7^6 \to 5^2 \cdot 7^5$ （连续两步 $L > 1$ ，击穿 2 步前驱配对），明确主路线 C 需升级为**多步块 / 高次幂势能银行 $\Psi(n)$** 才能突破 $\lvert S \rvert = 4$ 。
  - 将原“四座闭环桥”与“六条发散路线”彻底合并为**四条直通终点的主攻路线 A / B / C / D**（每条自身即完备闭环桥）加上**两条横向支撑引擎 S1 / S2**，明确标注了每条路的终点归约逻辑与相互供血关系。
* **2026-12-18（桥 B， $\lvert S \rvert = 4$ 进行中）**：[`proofs.md`](notes/proofs.md) 新增第 7.4 节（引理 7.4 创造不等式、引理 7.5 重游程、命题 7.6 $\lvert S \rvert = 4$ 结构），说明 $3 \cdot 7^6 \to 5^2 \cdot 7^5$ 型配对失效在循环中不可实现；新增 [`scripts/four_prime_sets.py`](scripts/four_prime_sets.py)，素数 $\le 500$ 的全部 4 元集合无循环。 $\lvert S \rvert = 4$ 的完整证明尚未完成。
* **2026-12-18（主路线 C 势函数 LP 与精确 No-Go 定理）**：新增 [`scripts/potential_lp.py`](scripts/potential_lp.py) ，用凸包最小范数对偶（Farkas 引理）与精确有理数 RREF 全面测试了 $X \le 43$ 上的 `linear` / `affine` / `bank` 三族单步势函数：
  - **严格证伪（精确整数证书）**：输出 9 边核心乘积恒等式 $\prod D(n_j)^{m_j} = \prod n_j^{m_j}$ （ $\sum m_j = 200$ ，排除所有完全加性单步势，No-Go 定理 C.1）与 25 边精确素数幂平衡证书（ $\sum m_j = 255{,}276$ ，排除全域上任意非线性逐素数可加单步势 $\sum w(p, v_p(n))$ ，No-Go 定理 C.3）；`affine` 在 `indeg >= 1` 核心亦于 $X = 37$ 不可行（24 边）。
  - **发现两大存活区（与引理 7.4 完美呼应）**：(i) `indeg >= 1` 核心区上的非线性 `bank` 至 $X = 41$ （418 边）仍可行（恰好印证引理 7.4：伊甸园 `indeg = 0` 状态是造成全域障碍的罪魁祸首）；(ii) **$\omega \le 3$ 类**上的 `bank` 至 $X = 43$ （2,383 边）仍可行且 LP 权函数呈明显凸性，**$\omega \le 2$ 类**上的 `affine` 至 $X = 97$ （1,087 边）仍可行。路线 C 现已精准收敛到“像集 / 有界 $\omega$ 凸势能银行”与“跨素数耦合势”。
* **2026-12-18（重大突破：纯笔算完全证明 $\lvert S \rvert = 4$ 无非平凡循环！）**：在 [`notes/proofs.md`](notes/proofs.md) 新增**定理 7.7**（对应 **L0.14**）及精确核验脚本 [`scripts/verify_S4_proof.py`](scripts/verify_S4_proof.py) ——将收紧版 AM-GM（ $\sum_{i=1}^4 c_i / p_i > 2$ ）与精确创造不等式（命题 7.6(1) 的 (2')）耦合，无需任何计算机搜索即可严格推出 $p_2 \le 11$ 并完全排除所有四素数集合（最后一组 $(3, 5, 7, p_4)$ 归约为 $(5 e_3 + 3 e_5) p_4 = 7^4 - 15 = 2 \cdot 1193$ ，因 $1193$ 为素数无解）。至此 `ReducedCycle` 的 (C3) 推进为 **$\lvert S \rvert \ge 5$**，主路线 B 前沿正式推进至 **$\lvert S \rvert = 5$ 与无固定 $S$ 限制的 $\omega \le 3$ 类**。
* **2026-12-18（Lean 4 Sprint 2 全面形式化完成，4 个新模块全部 0 `sorry` / 0 警告）**：
  - [`Valuations.lean`](Valuations.lean)：形式化 **L0.3–L0.7、L0.11–L0.12** 与**阶段 2 `ReducedCycle`（C0–C4）**（含 `exists_reducedCycle_of_not_fixed`、`sum_completely_additive_Bfactor_eq_rad` 与收紧版 AM-GM `two_lt_sum_maxVal_div_prime` ）。
  - [`NoGoPotentials.lean`](NoGoPotentials.lean)：以内核 `decide` 核验 9 边核心证书与 25 边素数幂平衡证书，零 `sorry` 证完 **No-Go 定理 C.1**（ `no_completely_additive_lyapunov` ）与 **No-Go 定理 C.3**（ `no_prime_additive_lyapunov` ）。
  - [`TwoCycles.lean`](TwoCycles.lean)：形式化 **L0.8**（ `two_cycle_iff_conj4` ）与 **L0.9**（ `two_cycle_omega_ge_59` 、 `two_cycle_prod_ge_primorial_277` 、 `two_cycle_max_gt` 、 `two_cycle_min_gt` ，给出 $\min(n, m) > 2.16 \times 10^{56}$ ）。
  - [`SmallSupport.lean`](SmallSupport.lean)：形式化 **L0.13**（定理 7.2 `exists_omega_ge_three` 与推论 7.3 `four_le_support_card` ）及 **L0.14**（定理 7.7 `five_le_support_card` ，纯笔算排除全部四素数循环，无任何穷举）。
* **2026-12-18（Lean 4 Sprint 3 完成：Layer 0 L0.1–L0.14 全部零 `sorry` 收官）**：
  - [`SquarefreeCycles.lean`](SquarefreeCycles.lean)：形式化 **L0.10**（无平方因子 $k$-循环满足 $\sum_{p \in S} 1/p > k / \lfloor k/2 \rfloor \ge 2$ 、 $\lvert S \rvert \ge 59$ 、 $\prod_{p \in S} p \ge \prod_{p \le 277} p$ ； $k = 3$ 时 $\sum 1/p > 3$ 且 $\lvert S \rvert \ge 336$ ）以及 2-循环奇偶约束（命题 5.4 `two_cycle_parity_bounds` ）与半素数归约（命题 5.5 `two_cycle_semiprime_iff` ）。
  - [`Subderivative.lean`](Subderivative.lean)：定义算术子导数 `subDeriv S` ，证明 Leibniz 法则与互素分解（引理 6.1），并零 `sorry` 证完 **Emmons–Xiao（2022） $\lvert S \rvert = 1$ 完整三分律**与 **$\lvert S \rvert = 2$ 完整三分律**（`subDeriv_singleton_trichotomy` 、 `subDeriv_pair_trichotomy` 、精确不动点刻画及无非平凡循环定理）。
* **2026-12-18（Sprint 4： $\omega \le 3$ 精确 Farkas No-Go 定理 C.4 / C.5 + 主路线 A1 模 4/模 3 定律与半素数/三素数巨下界，全部 Lean 4 零 `sorry` 证完）**：
  - **主路线 C / B（[`NoGoPotentials.lean`](NoGoPotentials.lean) 新增定理 C.4 & C.5）**：发现光滑盒 $\mathcal{B}(X)$ （即使推至 $X = 127$ 、31,823 边）中 $\omega \le 3$ 的 `bank` 仅因缺大素数构造 $7^6$ 呈假性可行；引入中继素数后提取出 **7 边线性证书 C.4**（素数 $\le 13$ ）与 **62 边极小 Farkas 电路 C.5**（核心边 $3^2 \cdot 5^4 \cdot 5347 \mapsto 3 \cdot 5^3 \cdot 7^6$ ，素数 $\le 5347$ ，零空间维数 1），经纯 `Bool` 内核 `decide` 零 `sorry` 证伪 $\omega \le 3$ 上任意 $\alpha(\omega(n)) + \sum w(p, v_p(n))$ 型单步势函数，明确 $\omega \le 3$ 必须转向多步轨迹摊还或跨素数耦合势。
  - **主路线 A1（新增 [`TwoCycleObstructions.lean`](TwoCycleObstructions.lean)）**：零 `sorry` 证完 **定理 5.6**（奇无平方因子 $\omega$ 为奇时 $n' \equiv \omega(n) \pmod{4}$ ；奇-奇 2-循环满足 $m \equiv \omega(n) \pmod{4}, \thinspace n \equiv \omega(m) \pmod{4}$ ；偶 2-循环满足 $\omega + 2 b_3 \equiv 2 \pmod{4}$ ）、**定理 5.7**（ $3 \mid m \implies d_1(n) \equiv d_2(n) \pmod{3}$ 且 $n \equiv m/3 \pmod{3}$ ）、**定理 5.8 & 5.10**（任意半素数 $m = q_1 q_2$ 满足 Giuga 同余 $p \mid (n/p + q_1^2)$ ，统一推出 $\omega(n) \ge 1412$ 、奇半素数 $\ge 1413$ 及 $n > 10^{5040}$ ）、**定理 5.9**（任意三素数 $\omega(m) = 3$ 推出 $\omega(n) \ge 67, \thinspace n > 10^{137}$ ；奇三素数推出 $n \equiv 3 \pmod{4}$ 、 $\omega(n) \ge 535, \thinspace n > 10^{1647}$ ）。
