# 算术导数（OEIS A003415）无非平凡循环：文献与已知结果

## 问题的出处与现状
- 命题“除不动点 0 和 p^p 外，n ↦ n' 没有循环”就是 [Ufnarovski & Åhlander 2003](https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf) 的 **Conjecture 3**：方程 n^(k) = n 只有平凡解 p^p。至今仍是开放问题。
- [OEIS A003415](https://oeis.org/A003415) 上 Antti Karttunen（2026-12-03）的注释把它写成：对 n > 0、k > 1，a^k(n) ≠ n（不动点除外），并注明 Conjecture 4 是它的特例。
- 更强的 **Conjecture 2**（同一篇）：对任意 n，迭代 n^(k) 要么最终为 0，要么趋于无穷，要么 n = p^p。它推出 Conjecture 3，也未被证明。

## 定义（Lean 里可以直接用）
- p' = 1（p 为素数），(ab)' = a'b + ab'，0' = 1' = 0。
- 闭式：n = ∏ p_i^{e_i} 时 n' = n · Σ e_i / p_i = Σ e_i · (n / p_i)（U–Å Theorem 1）。
- 最早系统研究：[Barbeau 1961](https://doi.org/10.4153/CMB-1961-013-0) (not read in full)。

## 已证明的部分结果（U–Å 2003）
1. **不动点**（Theorem 6）：n' = n ⇔ n = p^p。
2. **p^p 的倍数发散**（Theorem 4）：n = p^p·m、m > 1 ⇒ n' = p^p(m + m') > n，且 n^(k) ≥ n + k → ∞。所以循环里不会出现被某个 p^p 整除的数（p^p 本身除外）。
3. **赋值下降**（Theorem 5）：若 p^k ∥ n 且 0 < k < p，则 p^{k-1} ∥ n'。推论：若循环中某个元素被 p^k 整除，则周期至少为 k + 1。
4. **2-循环的归约**：若 n' = m、m' = n、m ≠ n，由 2 和 3 可知 n、m 都是无平方因子数。设 n = ∏p_i、m = ∏q_j，则 n' = n·Σ1/p_i = m、m' = m·Σ1/q_j = n，于是 (Σ1/p_i)(Σ1/q_j) = 1。U–Å 的 **Conjecture 4** 断言这个方程在不同素数中无解。也就是说，就连 2-循环也还没被排除。
5. 其他：合数 n 有 n' ≥ 2√n（Theorem 9）；n' ≥ n ⇒ (kn)' > kn（k > 1，Theorem 3）。

## 相关的推广：偏导数版本已经证完
[Emmons & Xiao 2022](https://cs.uwaterloo.ca/journals/JIS/VOL25/Xiao/xiao3.pdf)（JIS 25, Article 22.4.7；[arXiv:2201.12453](https://arxiv.org/abs/2201.12453)）研究对单个素数 p 的偏导数 D_p。他们证明 ord_p(D_p^i(x)) 最终周期（Theorem 9），并证明了三分律（Theorem 10）：D_p^i(x) 要么最终为 0，要么最终等于 a·p^p（不动点），要么发散到 ±∞。这正是 Conjecture 2 的偏导数版本，因此 D_p 没有非平凡循环。证明只涉及一个素数的赋值，形式化起来比完整版本容易，可以作为热身目标。他们还指出 U–Å 的 Conjecture 1 按原文表述并不成立，并给出了修正版本。

## 数值核对（本线程计算）
对所有 n ≤ 10^7 计算 n'（筛法），并在 [0, 10^7] 上的函数图里找循环：
- 不动点：4, 27, 3125, 823543（即 2^2、3^3、5^5、7^7）。
- 长度 > 1 的循环：**无**。
- 局限：轨道一旦超过 10^7 就不再跟踪，所以经过更大数的循环没有被排除。

## Lean 方面
- 在 Mathlib 中没有搜到算术导数（GitHub 代码搜索，只覆盖默认分支）；在 google-deepmind/formal-conjectures 里也没搜到 A003415。
- 社区里已有的定义（只看了定义所在行）：
  - thatnealpatel/proofs `GiugaDerivative.lean`：`def ad (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p * n.factorization p`
  - facebookresearch/atlas-lean `OeisA379240Wanted.lean`：`n.factorization.support.sum fun p => (n / p) * n.factorization p`
- 建议的引理顺序：p' = 1 → Leibniz 法则 → 闭式 → 不动点 ⇔ p^p → Theorem 4 → Theorem 5 → 2-循环归约到 Conjecture 4。

## 待核对的补充文献

下面这些来自 Eric 贴来的另一份分析（2026-12-18），**还没有逐篇核对**题目、年份和内容，引用前需要先查原文：

- Haukkanen, Merikoski & Tossavainen 关于算术子导数 $D_S$ 的系列论文（JIS 2016 *On arithmetic partial differential equations*；2019 *Arithmetic subderivatives and Leibniz-additive functions*；2020 关于 $p$-adic 连续性）。
- Emmons, Xiao 等，arXiv:2307.04912（偏导数与全导数推广到 $p$-adic 域和数域）。
- Grau & Oller-Marcén (2011)：Giuga 数 ⇔ $n' = an + 1$；primary pseudoperfect 数 ⇔ $n' = n - 1$。与 proofs.md 命题 5.5 的方程 $n' = q_1 n - q_1^2$ 同型。
- Borwein, Borwein, Borwein & Girgensohn (1996)：Giuga 数的下界与搜索算法；Butske, Jaje & Mayernik (2000)：primary pseudoperfect 数。可能适用于 2-循环的分支定界。
- Dahl, Olsson & Loiko；Westrick (2003)；Kovič (2012, JIS)；Balzarotti & Lava (2013)；En-naoui (2023, arXiv:2305.09445)。
- OEIS 相关条目：A099308、A099309、A256750。
