# 算术导数无非平凡循环：已证明的部分结果

本文整理 Ufnarovski–Åhlander 2003 的 **Conjecture 3**（算术导数除不动点外没有循环）目前能严格证明的部分。
主猜想仍然是开放的：下面没有一条结论能排除所有循环，但它们把反例逼进了很窄的范围。

每条结论都标了来源：**[U–Å]** 表示 Ufnarovski–Åhlander 2003 已有，**[新]** 表示本项目给出的证明或推广（据我们所知未见于文献，但没有做系统的查新），**[外部分析]** 表示 Eric 贴来的一份分析中的论断，这里逐条重新证明过。

计算方面的结果见 [computations.md](computations.md)，文献见 [literature.md](literature.md)。

## 0. 记号

- $n'$ 记算术导数：$0' = 1' = 0$，素数 $p' = 1$，$(ab)' = a'b + ab'$。
- $v_p(n)$ 为 $p$-进赋值，$\omega(n)$ 为不同素因子个数，$\operatorname{rad}(n) = \prod_{p \mid n} p$。
- 对数导数 $L(n) = n'/n$（$n \ge 1$）。
- $n$ 的轨道 $n, n', n'', \dots$；**$k$-循环**指 $n_0 \to n_1 \to \dots \to n_{k-1} \to n_0$，$n_{i+1} = n_i'$，且 $n_0$ 不是不动点。

## 1. 基本引理

**引理 1.1（闭式）[U–Å Thm 1]** 若 $n = \prod p^{e_p} \ge 1$，则
$$n' = n \sum_{p} \frac{e_p}{p} = \sum_p e_p \frac{n}{p}, \qquad L(n) = \sum_p \frac{e_p}{p}.$$

*证明.* 由 Leibniz 法则归纳得 $(p^e)' = e p^{e-1}$，再对 $n = \prod p^{e_p}$ 用 Leibniz 法则展开，每项 $\frac{n}{p^{e_p}} \cdot e_p p^{e_p - 1} = e_p \frac{n}{p}$。∎

推论：$L$ 完全加性，$L(ab) = L(a) + L(b)$。$n \ge 2$ 时 $n' \ge 1$，所以 $n' = 0 \iff n \le 1$。

**引理 1.2（因子分解形式）[新的表述]** 设 $n \ge 2$，$A = \{p : p \mid n\}$，$R = \operatorname{rad}(n)$，$e_p = v_p(n)$。令
$$T(n) = \sum_{p \in A} e_p \frac{R}{p}.$$
则 $n' = \dfrac{n}{R}\, T(n)$。如果对所有 $p \in A$ 都有 $p \nmid e_p$（例如 $e_p < p$），那么 $\gcd(T(n), R) = 1$，于是对每个 $p$：

- $p \in A$：$v_p(n') = e_p - 1$；
- $p \notin A$：$v_p(n') = v_p(T(n))$。

并且 $\omega(n') = \#\{p : e_p \ge 2\} + \omega(T(n))$。

*证明.* 由引理 1.1，$n' = \sum_p e_p \frac{n}{p} = \frac{n}{R} \sum_p e_p \frac{R}{p}$。对 $p \in A$，$T(n) \equiv e_p \frac{R}{p} \pmod p$，而 $p \nmid e_p$、$p \nmid R/p$，所以 $p \nmid T(n)$。$\frac{n}{R} = \prod p^{e_p - 1}$，赋值即得。∎

**引理 1.3（CRT 唯一性）[新]** 在引理 1.2 的条件下（$1 \le e_p < p$），给定支撑集 $A$ 和整数 $T$，满足 $T(n) = T$ 的 $n$ 至多一个：$e_p \equiv T \cdot (R/p)^{-1} \pmod p$ 唯一确定 $e_p \in [1, p-1]$。

这条引理是第 6 节高效穷举的基础。

## 2. 不动点

**定理 2.1 [U–Å Thm 6]** $n' = n \iff n = 0$ 或 $n = p^p$（$p$ 素数）。

*证明.* "⇐"：$(p^p)' = p \cdot p^{p-1} = p^p$。
"⇒"：设 $n' = n \ge 1$。$n = 1$ 时 $1' = 0$，矛盾，所以 $n \ge 2$。取素数 $p \mid n$，记 $e = v_p(n) \ge 1$。

- 若 $e < p$：$p \nmid e$，由引理 1.2，$v_p(n') = e - 1 \ne e$，矛盾。
- 若 $e \ge p$：写 $n = p^p c$。由 Leibniz，$n' = p^p c + p^p c' = p^p (c + c')$。$n' = n$ 推出 $c' = 0$，即 $c = 1$，所以 $n = p^p$。∎

## 3. $p^p$ 的倍数发散

**定理 3.1 [U–Å Thm 4]** 若 $n = p^p c$，$c \ge 2$，则 $n' = p^p (c + c')$，$c + c' > c \ge 2$。因此轨道严格递增，$n^{(k)} \ge p^p (c + k)$，永不回到 $n$。

*证明.* 公式同上。$c \ge 2$ 时 $c' \ge 1$。新的余因子 $c + c' \ge 3$，可以归纳。∎

**推论 3.2.** 非平凡循环中没有元素被任何 $p^p$ 整除。（$p^p$ 本身是不动点；$p^p c$，$c \ge 2$ 发散；$c = 0$ 时 $n = 0$ 也是不动点。）

## 4. $k$-循环的结构定理

设 $n_0 \to \dots \to n_{k-1} \to n_0$ 是非平凡 $k$-循环（$k \ge 2$）。所有 $n_i \ge 2$：若某个 $n_i \le 1$，则后继是 $0$，$0$ 是不动点，回不来。

**定理 4.1（赋值的游程结构）[U–Å Thm 5 的推论，表述为新]** 对每个素数 $p$：

1. 所有 $v_p(n_i) < p$（推论 3.2）。
2. 若 $v_p(n_i) = e \ge 1$，则 $v_p(n_{i+1}) = e - 1$（引理 1.2，因为 $1 \le e < p$ 时 $p \nmid e$）。
3. 因此沿循环，$v_p$ 的序列（循环意义下）是若干个形如 $(e, e-1, \dots, 1, 0)$ 的下降段首尾相接，只有从 $0$ 才能"跳"到正值。
4. 每个下降段长 $e + 1 \le k$，所以 $v_p(n_i) \le \min(p, k) - 1$。

*证明.* 1、2 已说明，3 是 2 的直接推论。对 4：若 $v_p(n_i) = e \ge k$，反复用 2 得 $v_p(n_{i+k}) = e - k \ne e$，与 $n_{i+k} = n_i$ 矛盾。所以 $e \le k - 1$，每段在 $k$ 步内降到 $0$。∎

**推论 4.2.**

- (a) $\gcd(n_0, \dots, n_{k-1}) = 1$：每个素数的赋值在循环里都取到 $0$。
- (b) $v_2(n_i) \le 1$，且没有相邻的两个偶数（$v_2$：$1 \to 0$）。
- (c) $k = 2$：所有 $n_i$ 无平方因子。
- (d) $k = 3$：所有 $n_i$ 无立方因子，且每个素数在循环中的赋值模式（循环移位意义下）只能是 $(0,0,0)$、$(1,0,0)$、$(2,1,0)$。[外部分析，已核验]

**定理 4.3（乘积与 AM-GM）[外部分析，已核验并加强]**

1. $\prod_{i} L(n_i) = \prod_i \frac{n_{i+1}}{n_i} = 1$。
2. 各 $L(n_i) > 0$ 且不全等于 $1$（若 $L(n_i) = 1$ 则 $n_{i+1} = n_i$，是不动点）。由严格 AM-GM，$\sum_i L(n_i) > k$。
3. **[新] 加强：** 设 $S$ 为整除某个 $n_i$ 的素数集合，$E_p = \min(p-1, k-1)$。则
$$\sum_{p \in S} \frac{E_p}{p} > 2.$$

*证明 3.* $\sum_i L(n_i) = \sum_{p \in S} \frac{1}{p} \sum_i v_p(n_i)$。由定理 4.1，$p$ 的赋值序列由长度 $\ell_j = e_j + 1$（$\sum_j \ell_j = k$）的段组成，段内和为 $e_j(e_j+1)/2 = \ell_j e_j / 2 \le \ell_j E_p / 2$。故 $\sum_i v_p(n_i) \le k E_p / 2$，代入 2 即得。∎

例：$k = 2$ 时为 $\sum_{p \in S} 1/p > 2$（见第 5 节）；$k = 3$ 时为 $\frac{1}{2}[2 \in S] + \sum_{p \in S, p \ge 3} \frac{2}{p} > 2$，所以 $S$ 至少含 4 个奇素数。

## 5. 2-循环

设 $n \to m \to n$，$n \ne m$。由推论 4.2(c)，$n, m$ 无平方因子。

**引理 5.1 [外部分析，已核验]** 无平方因子的 $n \ge 2$ 满足 $\gcd(n, n') = 1$。

*证明.* 对 $p \mid n$，$n = p r$，$p \nmid r$，$n' = r + p r'$，$\equiv r \not\equiv 0 \pmod p$。∎

于是 $\gcd(n, m) = 1$，$n = \prod_{p \in P} p$，$m = \prod_{q \in Q} q$，$P \cap Q = \emptyset$。

**定理 5.2（与 Conjecture 4 等价）[外部分析，已核验]** 对不交的非空有限素数集 $P, Q$，令 $n = \prod P$，$m = \prod Q$。则
$$\Big(\sum_{p \in P} \tfrac{1}{p}\Big)\Big(\sum_{q \in Q} \tfrac{1}{q}\Big) = 1 \iff n' = m \text{ 且 } m' = n.$$
因此"没有 2-循环"与"不交素数集版的 U–Å Conjecture 4"完全等价。

*证明.* "⇐"：$L(n) L(m) = \frac{m}{n} \cdot \frac{n}{m} = 1$。
"⇒"：左边就是 $L(n) L(m) = \frac{n' m'}{n m} = 1$，即 $n' m' = nm$。由 $\gcd(n, n') = 1$ 得 $n \mid m'$；同理 $m \mid n'$。写 $m' = a n$，$n' = b m$（$a, b \ge 1$），则 $ab\, nm = nm$，$a = b = 1$。∎

**定理 5.3（规模下界）[外部分析，已核验数值]** 设 $n < m$ 是 2-循环。

1. $L(n) = m/n > 1 > L(m) = n/m$，且 $L(n) + L(m) = \sum_{p \mid nm} 1/p > 2$（AM-GM）。
2. 前 58 个素数（到 271）倒数和为 $1.99874\ldots < 2$，前 59 个（到 277）为 $2.00235\ldots > 2$。所以 $\omega(nm) \ge 59$，$nm \ge 277\# \approx 8.77 \times 10^{112}$，$m > \sqrt{277\#} \approx 2.96 \times 10^{56}$。
3. $n > 2.16 \times 10^{56}$。理由：若 $n < 149\#$（前 35 个素数之积，$\approx 1.49 \times 10^{57}$），则 $\omega(n) \le 34$，$L(n) \le \sum_{i \le 34} 1/p_i < 1.8798$，于是 $277\# \le nm = L(n) n^2 < 1.8798\, n^2$。

数值由 `../scripts/two_cycle_bounds.py` 用精确有理数算出。

**命题 5.4（奇偶约束）[新的整理]** 设 $n < m$ 为 2-循环。无平方因子的奇数 $x$ 满足 $x' \equiv \omega(x) \pmod 2$。由此：

- $n, m$ 至多一个是偶数。
- 若 $2 \mid n$：$\omega(m)$ 为偶数。
- 若 $2 \mid m$：$n$ 为奇数且 $\omega(n)$ 为偶数；又 $L(n) > 1$ 而前 8 个奇素数倒数和 $< 1$，故 $\omega(n) \ge 10$。
- 若都为奇数：$\omega(n), \omega(m)$ 都是奇数，且 $\omega(n) \ge 9$。

**命题 5.5（较大元素是半素数的情形）[新]** 若 $m = q_1 q_2$（$q_1 < q_2$），则 $n = q_1 + q_2$，且 2-循环等价于：$n$ 无平方因子、$q_1 \nmid n$、$n - q_1$ 是素数，并且
$$n' = q_1 n - q_1^2 .$$
对 $p \mid n$ 这给出同余 $n/p \equiv -q_1^2 \pmod p$，与 Giuga 数（$n/p \equiv 1$）和 primary pseudoperfect 数（$n/p \equiv -1$）同型。

- $q_1 = 2$：$n$ 为奇数，$L(n) = 2 - 4/n$。因为 $n > 2 \times 10^{56}$，需要奇素数倒数和 $> 1.99$，这至少要 1300 个奇素数（到 10663），所以 $n > 10^{4586}$。
- $q_1 \ge 3$：$L(n) = q_1 - q_1^2/n > q_1 - 1$，需要 $\sum_{p \mid n,\, p \ne q_1} 1/p > q_1 - 1 \ge 2$，规模更大。

*证明.* $m' = q_1 + q_2 = n$。反过来若 $n$ 满足条件，令 $q_2 = n - q_1$，$m = q_1 q_2 = q_1(n - q_1) = n'$，$m' = n$。∎

**定理 5.6（2-循环精确模 4 定律）[新，Lean 已证：`TwoCycleObstructions.lean`]** 记 $b_3(x) = \#\{p \mid x : p \equiv 3 \pmod 4\}$。
1. 对任意奇无平方因子数 $x \ge 1$，因奇素数均满足 $p^2 \equiv 1 \pmod 4$，故 $x / p \equiv p x \pmod 4$，从而在 $\mathbb{Z}/4\mathbb{Z}$ 中有 $x' \equiv x \cdot (\omega(x) + 2 b_3(x)) \pmod 4$。
   - 若 $\omega(x)$ 为奇数：无论 $b_3(x)$ 奇偶，$x \equiv (-1)^{b_3(x)} \pmod 4$ 与 $\omega(x) + 2 b_3(x)$ 相乘后 $b_3(x)$ 精确抵消，恒有 **$x' \equiv \omega(x) \pmod 4$**（与 $x$ 的素因子无关！）。
   - 若 $\omega(x)$ 为偶数：恒有 $x' \equiv \omega(x) + 2 b_3(x) \pmod 4$。
2. 由此对任意非平凡 2-循环 $(n, m)$：
   - **奇-奇情形**：$m \equiv \omega(n) \pmod 4$ 且 $n \equiv \omega(m) \pmod 4$。
   - **偶-$m$ 情形（$2 \mid m$）**：$n$ 为奇、$\omega(n)$ 为偶、$\omega(n) + 2 b_3(n) \equiv 2 \pmod 4$ 且 $n \equiv m/2 + 2(\omega(m) - 1) \pmod 4$（$2 \mid n$ 情形完全对称）。

**定理 5.7（2-循环精确模 3 定律）[新，Lean 已证：`TwoCycleObstructions.lean`]** 记 $d_r(x) = \#\{p \mid x : p \equiv r \pmod 3\}$（$r \in \{1, 2\}$）。对无平方因子且 $3 \nmid x$ 的整数，因 $p^2 \equiv 1 \pmod 3$，在 $\mathbb{Z}/3\mathbb{Z}$ 中有 $x' \equiv x(d_1(x) - d_2(x)) \pmod 3$。故在任意 2-循环 $(n, m)$ 中，若 $3 \mid m$，则必有 $3 \nmid n$、$d_1(n) \equiv d_2(n) \pmod 3$ 且 $n \equiv m/3 \pmod 3$（$3 \mid n$ 对称）。

**定理 5.8 & 5.10（半素数 $m = q_1 q_2$ 的 Giuga 同余与统一巨下界）[新，Lean 已证：`TwoCycleObstructions.lean`]** 设 $(n, m)$ 为 $n < m$ 且 $\omega(m) = 2$（即 $m = q_1 q_2$，$q_1 < q_2$）的 2-循环。
1. **Giuga 同余**：由 $n' + q_1^2 = q_1 n$，对每个 $p \mid n$ 严格有 $p \mid (n/p + q_1^2)$。
2. **统一奇素数倒数下界**：
   - 若 $q_1 = 2$：$2 \nmid n$，由 $m > 2.96 \times 10^{56}$ 得 $q_2 > 10^{55}$，故 $L(n) = \frac{2 q_2}{2 + q_2} > 1.99999$。
   - 若 $q_1 \ge 3$：$n = q_1 + q_2$ 为偶（$2 \mid n$）；若 $q_1 = 3$ 则 $q_2 > 100 \implies L(n) > 5/2$，若 $q_1 \ge 5$ 则由 $q_2 > q_1$ 直接有 $L(n) = \frac{q_1 q_2}{q_1 + q_2} > \frac{q_1}{2} \ge \frac{5}{2}$。减去 $1/2$ 后，奇素因子倒数和 $> 2 > 1.99999$。
   - （注：原命题 5.5 注释中的“$L(n) > q_1 - 1$”在 $q_1 \approx q_2$ 时不成立，正确的一致下界是 $L(n) > q_1 / 2 \ge 5/2$，且依然推出更强的统一巨下界！）
3. **统一规模下界**：前 1411 个奇素数（至 $11783$）的 $10^8$ 缩放倒数和 $\le 199{,}994{,}278 / 10^8 < 1.99999$，故统一迫使 **$\omega(n) \ge 1412$**（奇半素数时 $2 \mid n$ 故 $\omega(n) \ge 1413$），且 **$n \ge \prod_{3 \le p \le 11789} p > 10^{5040}$**（刷新原 $q_1 = 2$ 的 $10^{4586}$ 下界）。

**定理 5.9（三素数 $m = q_1 q_2 q_3$ 统一界）[新，Lean 已证：`TwoCycleObstructions.lean`]** 设 $(n, m)$ 为 $n < m$ 且 $\omega(m) = 3$（$m = q_1 q_2 q_3$，$q_1 < q_2 < q_3$）的 2-循环。由 $m > 2.96 \times 10^{56}$ 得 $q_3 > 6 \times 10^{18}$。
- 按 $(q_1, q_2)$ 分流：$(2, 3)$ 给 $L(n) > 1.19999$（跳过 $2, 3$，需 $\omega(n) \ge 67, n > 10^{137}$）；$(2, 5)$ 给 $L(n) > 1.42857$（跳过 $2, 5$，需 $\omega(n) \ge 111, n > 10^{254}$）；$q_1 = 2, q_2 \ge 7$ 给 $L(n) > 1.55555$（跳过 $2$，需 $\omega(n) \ge 76, n > 10^{158}$）；
- 若 $m$ 为奇三素数（$q_1 \ge 3$）：由 $\omega(m) = 3$ 为奇得 $n$ 为奇，定理 5.6 立即给出 $n \equiv 3 \pmod 4$，且 $L(m) < \frac{1}{3} + \frac{1}{5} + 10^{-18} \implies L(n) > 1.87499$（奇素数），需 **$\omega(n) \ge 535$ 且 $n \ge \prod_{3 \le p \le 3863} p > 10^{1647}$**。
- 合并全部情形：任意三素数 2-循环均满足 **$\omega(n) \ge 67$ 且 $n > 10^{137}$**。∎

## 6. 只含有限个素数的循环

**引理 6.1 [外部分析，已核验]** 对有限素数集 $S$，记 $D_S(n) = n \sum_{p \in S} v_p(n)/p$（子导数）。若 $n = s u$，$s$ 是 $S$-光滑数，$u$ 与 $S$ 互素，则 $D_S(n) = D_S(s)\, u$。在 $S$-光滑数上 $D_S$ 与 $'$ 一致。

**定理 6.2（有限化）[新的表述]** 每个非平凡循环都落在某个有限盒
$$\mathcal{B}_S = \{ \textstyle\prod_{p \in S} p^{e_p} : 0 \le e_p < p \}$$
里（$S$ 取循环中出现的全部素数，见推论 3.2）。所以"所有元素都是 $X$-光滑的循环不存在"是一个有限问题，对每个 $X$ 可以穷举验证。

**计算结果 6.3.** 对 $S = \{p \le X\}$ 穷举 $\mathcal{B}_S$ 中的图 $s \to s'$（只保留 $s'$ 仍在盒内的边），没有任何循环。两条线独立完成：

- 计算线：直接遍历盒，$X \le 29$（$6.47 \times 10^9$ 个状态），见 [computations.md](computations.md)。
- 本线：用引理 1.3 只枚举 $T$，$X \le 23$ 的结果与直接遍历完全一致（盒内边数 5463），并推进到更大的 $X$（见 computations.md）。

**推论 6.4.** 每个非平凡循环都至少含一个大于 $X$ 的素因子（$X$ 为 6.3 中已验证的上限）。

**定理 6.5（$|S| \le 2$ 的子导数没有非平凡循环）[外部分析的三分律；这里给一个只针对循环的更短证明]** 设 $S = \{q, p\}$。只需证明 $'$ 在 $\{q,p\}$-光滑数上没有非平凡循环（引理 6.1）。设循环元素 $q^a p^b$，$a < q$，$b < p$。

- $a, b \ge 1$：$T = a p + b q$ 与 $pq$ 互素且 $> 1$，后继含 $S$ 以外的素因子，不在类内。
- $a = 0$，$b \ge 1$：后继 $b\, p^{b-1}$，$p \nmid b$，所以需要 $b = q^c$。若 $c = 0$ 则 $b = 1$，后继为 $1$，再到 $0$。若 $c \ge 1$ 则 $b \ge q \ge 2$，后继 $q^c p^{b-1}$ 两个指数都 $\ge 1$，下一步落入上一种情况。
- $b = 0$，$a \ge 1$：后继 $a\, q^{a-1}$，而 $a < q < p$，$a$ 与 $pq$ 互素，所以只能 $a = 1$，后继为 $1$。

所以每条轨道至多两步就离开 $\{q,p\}$-光滑数或者到达 $0$，没有循环。$|S| = 1$ 是 Emmons–Xiao 2022 偏导数结果的特例。∎

## 7. 每个元素至多两个素因子的循环

**命题 7.1 [新]** 若非平凡循环中所有元素满足 $\omega(n_i) \le 2$，则每个元素属于以下两类之一：

- **I 型** $x^a$：$2 \le a < x$，且 $a = w^i$ 是另一个素数 $w$ 的幂；后继 $x^{a-1} w^i$。
- **II 型** $x^\alpha y$（$\alpha \ge 1$）：后继 $x^{\alpha - 1} \cdot T$，$T = \alpha y + x$；当 $\alpha \ge 2$ 时 $T$ 必须是素数幂。

两个指数都 $\ge 2$ 的元素不能出现。

*证明.* 由引理 1.2，$\omega(n') = \#\{p : e_p \ge 2\} + \omega(T)$，且 $\omega(T) \ge 1$（$T > 1$；$T = 1$ 只在 $n$ 为素数时发生，此时后继 $1$，再到 $0$）。∎

**定理 7.2 [新]** 不存在所有元素都满足 $\omega(n_i) \le 2$ 的非平凡循环。

*证明.* 设有这样的循环。由定理 4.3，$\prod_i L(n_i) = 1$ 且 $L$ 不全为 $1$，所以至少有一个元素 $L(n_i) > 1$。

**第一步：$L > 1$ 的元素长什么样。** I 型 $x^a$ 有 $L = a/x < 1$；II 型 $x y$ 有 $L = 1/x + 1/y < 1$。所以 $n_i = x^\alpha y$，$\alpha \ge 2$，且
$$L(n_i) = \frac{\alpha}{x} + \frac{1}{y} > 1 \iff \alpha > \frac{x(y-1)}{y}.$$
因为 $\alpha \le x - 1$，若 $y > x$ 则右边 $> x - 1$，不可能。所以 $y < x$，并且 $L(n_i) \le \frac{x-1}{x} + \frac{1}{y} < 1 + \frac{1}{y}$。又 $2 \le \alpha \le x - 1$，故 $x \ge 3$。

**第二步：$n_i$ 的前驱 $n_{i-1}$ 只有两种可能。** 看 $v_x(n_{i-1})$。

- 若 $v_x(n_{i-1}) = \alpha + 1 \ge 3$（下降而来）：
  - $n_{i-1} = x^{\alpha+1}$（I 型）：后继 $x^\alpha (\alpha + 1)$，要等于 $x^\alpha y$ 需 $y = \alpha + 1$。代入 $\alpha > x(y-1)/y$ 得 $y > x$，矛盾。
  - $n_{i-1} = x^{\alpha+1} u$（II 型）：后继 $x^\alpha T$，$T = (\alpha+1) u + x > x$，要 $T = y$ 则 $y > x$，矛盾。
- 若 $v_x(n_{i-1}) = 0$（跳跃而来），$x^\alpha$ 来自 $T(n_{i-1})$：
  - $n_{i-1} = z^a$（I 型，$a = x^\alpha$）：后继 $z^{a-1} x^\alpha$，要等于 $x^\alpha y$ 需 $a = 2$，但 $a = x^\alpha \ge 9$，矛盾。
  - **(A)** $n_{i-1} = z^\beta w$，$\beta \ge 2$：后继 $z^{\beta-1} x^\alpha$（$x^\alpha = \beta w + z$），要等于 $x^\alpha y$ 需 $\beta = 2$、$z = y$。即 $n_{i-1} = y^2 w$，$2w + y = x^\alpha$。
  - **(B)** $n_{i-1} = z w$：后继 $T = z + w = x^\alpha y$。

**第三步：每一对 $(n_{i-1}, n_i)$ 的 $L$ 乘积小于 1。**

- (A)：$y^2$ 出现说明 $y \ge 3$（$v_y < y$）。于是 $\alpha > 2x/3$，而 $x > y \ge 3$ 推出 $x \ge 5$、$\alpha \ge 4$、$x^\alpha \ge 625$，所以 $w = (x^\alpha - y)/2 \ge 310$。
$$L(n_{i-1}) L(n_i) < \Big(\frac{2}{y} + \frac{1}{310}\Big)\Big(1 + \frac{1}{y}\Big) \le \Big(\frac{2}{3} + \frac{1}{310}\Big)\cdot\frac{4}{3} < 0.9 .$$
- (B)：$z + w = x^\alpha y \ge 3^2 \cdot 2 = 18$，所以 $\frac1z + \frac1w \le \frac12 + \frac1{16}$（一个是 2 时最大）。
$$L(n_{i-1}) L(n_i) < \Big(\frac12 + \frac1{16}\Big) \cdot \frac{3}{2} < 0.85 .$$

两种情况下 $L(n_{i-1}) < 1$，所以 $n_{i-1}$ 本身不是 $L > 1$ 的元素，不同的 $L > 1$ 元素配出的对互不相交。

**第四步：矛盾。** 把每个 $L > 1$ 的元素和它的前驱配对。每对的乘积 $< 1$，其余元素的 $L \le 1$，所以 $\prod_i L(n_i) < 1$，与 $\prod_i L(n_i) = 1$ 矛盾。∎

**推论 7.3 [新]** 对任意三个素数 $S = \{p, q, r\}$，子导数 $D_S$ 没有非平凡循环；等价地，$'$ 在 $\{p,q,r\}$-光滑数上没有非平凡循环。

*证明.* 由引理 6.1，只需看 $'$ 在 $S$-光滑数上的循环。含三个素数的元素 $n$，其 $T(n)$ 与 $p, q, r$ 都互素且 $> 1$，后继不再是 $S$-光滑数。所以循环里每个元素 $\omega \le 2$，由定理 7.2 不存在。∎

这推广了 $|S| \le 2$ 的情形（定理 6.5）。对 $\omega \le 2$ 的循环，我们还对所有素数 $\le 3000$ 做了穷举作为独立核对（见 computations.md），没有循环，与定理一致。

### 7.4 桥 B 的下一级：$\lvert S \rvert = 4$（✅ 已完全证明）

这一小节先给出引理 7.4–7.6，再把加强版 AM-GM 与创造不等式耦合起来，给出**纯笔算、无需任何计算机穷举**的完整证明：**任何四个素数的子导数 $D_S$ 都没有非平凡循环**（定理 7.7）。

**引理 7.4（创造不等式）[新]** 在任意非平凡循环中，若素数 $x$ 在第 $j$ 步不出现（$x \nmid n_j$）而在第 $j+1$ 步以指数 $c$ 出现，则
$$x^c \mid B_j, \qquad x^c \le B_j = R_j\, L(n_j) < \omega(n_j)\, R_j \le \omega(n_j) \prod_{p \in S \setminus \{x\}} p .$$

*证明.* 由 (C2)，$n_{j+1} = u_j B_j$，$u_j$ 的素因子都整除 $n_j$，所以 $x^c \mid B_j$。$L(n_j) = \sum e_p/p$ 的每一项 $< 1$，故 $L(n_j) < \omega(n_j)$。∎

**引理 7.5（重游程）[新]** 设非平凡 $k$-循环中所有 $\omega(n_i) \le r$。则存在素数 $x$ 和 $x$ 的一段游程（指数从 $c$ 降到 $1$），使
$$\frac{c + 1}{2x} > \frac{1}{r}.$$

*证明.* 把 $\sum_i L(n_i)$ 按素数和游程拆开：一段起始指数为 $c$ 的游程贡献 $\frac{1}{x}(c + (c-1) + \cdots + 1) = \frac{c(c+1)}{2x}$。所有游程的 $c$ 之和等于 $\sum_i \omega(n_i) \le r k$。由 (C4)，$\sum_i L(n_i) > k \ge \frac{1}{r} \sum c$，所以 $\sum_{\text{游程}} c \big( \frac{c+1}{2x} - \frac1r \big) > 0$，至少有一项为正。∎

**命题 7.6（$|S| = 4$ 的结构）[新]** 设非平凡循环的支撑集 $S$ 恰有 4 个素数，$M = \max S$。

1. 有某个元素 $\omega = 3$（否则与定理 7.2 矛盾）；它的 $B = d^f$（$f \ge 1$），$d$ 是 $S$ 中缺的那个素数，且它的三个指数中至少一个为 $1$（否则后继含全部 4 个素数，与 (C3) 矛盾）。
2. $v_M(n_i) \le 3$ 对所有 $i$ 成立；$v_M = 3$ 只可能来自某个支撑为 $S \setminus \{M\}$、满足 $B = M^3$ 的元素。
3. 引理 7.5 中的重游程（$r = 3$，即 $c > \frac{2x}{3} - 1$）不可能属于 $M$。

*证明.* 1 见上。2：由引理 7.4，$M$ 被创造时 $M^c \le B_j < \omega(n_j) R_j$，而 $n_j$ 的素因子都 $< M$。$\omega(n_j) = 1$ 时 $B_j = e < $ 那个素数 $< M$，不可能被 $M$ 整除；$\omega(n_j) = 2$ 时 $M^c < 2M^2$，$c \le 2$；$\omega(n_j) = 3$ 时 $M^c < 3M^3$，$c \le 3$（$M \ge 7$）。$c = 3$ 时 $\operatorname{supp}(n_j) = S \setminus \{M\}$，$B_j$ 只能是 $M$ 的幂，即 $B_j = M^3$。3：$c \le 3$ 且 $c > 2M/3 - 1$ 推出 $M < 6$，而 4 个素数中最大的至少是 7。∎

**定理 7.7（四素数子导数无非平凡循环）[新]** 对任意四个素数 $S = \lbrace p_1 < p_2 < p_3 < p_4 \rbrace$ ，算术子导数 $D_S$ 没有非平凡循环。等价地，算术导数的任意非平凡循环至少使用 5 个不同的素数（ $\lvert S \rvert \ge 5$ ）。

*证明.* 反设存在支撑集恰为 $S = \lbrace p_1 < p_2 < p_3 < p_4 \rbrace$ 的非平凡 $k$-循环 $(n_0, \dots, n_{k-1})$ 。记 $c_i = \max_{0 \le j < k} v_{p_i}(n_j)$ ，由定理 4.1 有 $1 \le c_i \le p_i - 1$ 。所有算术检验亦已由 `../scripts/verify_S4_proof.py` 精确核验。

**第一步：两条核心不等式。**
1. **收紧版 AM-GM**：把定理 4.3(3) 证明中的 $E_p$ 换为各素数在循环中实际达到的最大指数 $c_i$ （每段长度为 $\ell = e + 1$ 的下降段满足 $e \le c_i$ ，段内之和 $\frac{e}{2}\ell \le \frac{c_i}{2}\ell$ ），立即得
   $$\frac{c_1}{p_1} + \frac{c_2}{p_2} + \frac{c_3}{p_3} + \frac{c_4}{p_4} > 2. \tag{1}$$
2. **精确创造不等式**：对每个 $i$ ，取达到 $v_{p_i}(n_{j+1}) = c_i$ 的步 $j$ 。因 $c_i$ 最大，不可能由 $c_i + 1$ 下降而来，故 $v_{p_i}(n_j) = 0$ 且 $p_i^{c_i} \mid B_j$ 。由引理 7.4 有 $p_i^{c_i} < 3 \prod_{t \ne i} p_t$ 。更精确地，记 $S \setminus \lbrace p_i \rbrace = \lbrace q, r, s \rbrace$ ：若 $\omega(n_j) = 3$ ，由命题 7.6(1) 三个指数中至少一个为 $1$ ；若 $\omega(n_j) \le 2$ ，则 $B_j$ 严格更小。于是总有
   $$p_i^{c_i} \le \max_{\lbrace a, b, d \rbrace = \lbrace q, r, s \rbrace} (b d + c_b a d + c_d a b), \tag{2'}$$
   特别地对 $i \in \lbrace 2, 3, 4 \rbrace$ 有 $L(n_j) < 2 + \frac{1}{p_1}$ ，即 $p_i^{c_i} < \left(2 + \frac{1}{p_1}\right) \prod_{t \ne i} p_t$ 。

**第二步：先推出 $p_2 \le 11$ 。**
- 由命题 7.6(2) 得 $c_4 \le 3$ ，且由 $c_4 \ge 1$ 得 $p_4 < 3 p_1 p_2 p_3$ 。
- 若 $p_3 \ge 11$ ：对 $i = 3$ 用引理 7.4 得 $p_3^{c_3} < 3 p_1 p_2 p_4 < 9 p_1^2 p_2^2 p_3 < 9 p_3^5$ ，即 $p_3^{c_3 - 5} < 9 < p_3$ ，故 $c_3 \le 5$ 。代入 (1) 与 $c_1 \le p_1 - 1, c_2 \le p_2 - 1$ 得
  $$\frac{1}{p_1} + \frac{1}{p_2} < \frac{c_3}{p_3} + \frac{c_4}{p_4} \le \frac{5}{p_3} + \frac{3}{p_4} < \frac{8}{p_3}. \tag{3}$$
  因 $p_1 < p_2$ ，左边 $> 2 / p_2$ ，故 $p_3 < 4 p_2$ 。
- 反设 $p_2 \ge 13$ ，则 $p_3 \ge 17 > 11$ ，故 $c_3 \le 5, c_4 \le 3, p_3 < 4 p_2$ 。对 $i = 2$ 用引理 7.4 得 $p_2^{c_2} < 3 p_1 p_3 p_4 < 9 p_1^2 p_2 p_3^2 < 9 p_2^3 (4 p_2)^2 = 144 p_2^5$ ，故 $p_2^{c_2 - 5} < 144 < 13^2 \le p_2^2$ ，推出 $c_2 \le 6$ 。代入 (1) 得
  $$1 < 1 + \frac{1}{p_1} < \frac{6}{p_2} + \frac{5}{p_3} + \frac{3}{p_4} \le \frac{6}{13} + \frac{5}{17} + \frac{3}{19} = \frac{3836}{4199} < 1,$$
  矛盾！因此必有 $p_2 \le 11$ 。

**第三步：逐一排除 $p_2 \le 11$ 的全部三种情形。**

- **情形 A（ $p_1 = 2$ ）**：$c_1 = 1$ ，由 (1) 需 $\frac{c_3}{p_3} + \frac{c_4}{p_4} > \frac{1}{2} + \frac{1}{p_2}$ 。
  - 若 $p_3 \ge 11$ ：由 (3) 有 $p_3 < 16$ ，即 $p_3 \in \lbrace 11, 13 \rbrace$ 。当 $p_3 = 13$ 时 $\frac{5}{13} + \frac{3}{17} < \frac{1}{2} + \frac{1}{11}$ ，矛盾；当 $p_3 = 11$ 时 $p_2 \le 7$ ，$p_4 < 3 \cdot 2 \cdot 7 \cdot 11 = 462$ ，故 $11^{c_3} < 3 \cdot 2 \cdot 7 \cdot 462 = 19404 < 11^5$ 得 $c_3 \le 4$ ，而 $\frac{4}{11} + \frac{3}{13} < \frac{1}{2} + \frac{1}{7}$ ，矛盾。
  - 故 $p_3 \le 7$ ，只剩 $(2, 3, 7)$ 、 $(2, 5, 7)$ 、 $(2, 3, 5)$ ：
    - $(2, 3, 7)$ ：由 (2') 得 $p_4 \le 85$ ，因 $p_4 \ge 11$ 且 $11^2 > 85$ 故 $c_4 = 1$ ；再由 (2') 得 $7^{c_3} \le 7 \cdot 85 + 6 = 601 < 7^4$ 故 $c_3 \le 3$ ，但 $\frac{1}{2} + \frac{2}{3} + \frac{3}{7} + \frac{1}{11} < 2$ ，矛盾。
    - $(2, 5, 7)$ ：由 (2') 得 $p_4 \le 151 < 11^3$ 故 $c_4 \le 2$ ；再由 (2') 得 $7^{c_3} \le 13 \cdot 151 + 20 = 1983 < 7^4$ 故 $c_3 \le 3$ ，但 $\frac{1}{2} + \frac{4}{5} + \frac{3}{7} + \frac{2}{11} < 2$ ，矛盾。
    - $(2, 3, 5)$ ：由 (2') 得 $p_4 \le 59 < 7^3$ 故 $c_4 \le 2$ ，且 $5^{c_3} \le 7 p_4 + 12$ 。若 $p_4 \ge 11$ 则 $11^2 > 59 \Rightarrow c_4 = 1$ 且 $7 \cdot 59 + 12 = 425 < 5^4 \Rightarrow c_3 \le 3$ ，但 $\frac{1}{2} + \frac{2}{3} + \frac{3}{5} + \frac{1}{11} < 2$ ；若 $p_4 = 7$ 则 $7 \cdot 7 + 12 = 61 < 5^3 \Rightarrow c_3 \le 2$ ，但 $\frac{1}{2} + \frac{2}{3} + \frac{2}{5} + \frac{2}{7} < 2$ ，均矛盾。

- **情形 B（ $p_1 \ge 3, p_2 = 11$ ）**：$p_3 \ge 13$ ，故 $c_3 \le 5$ 。对 $i = 2, 4$ 用 $L < 2 + 1 / p_1$ ：
  - $(3, 11)$ ：由 (3) 得 $p_3 < \frac{8}{1/3 + 1/11} < 19$ ，故 $p_3 \in \lbrace 13, 17 \rbrace$ 。$p_3 = 17$ 时 $p_4 < 7 \cdot 11 \cdot 17 = 1309 < 19^3 \Rightarrow c_4 \le 2$ ，但 $\frac{5}{17} + \frac{2}{19} < \frac{1}{3} + \frac{1}{11}$ ；$p_3 = 13$ 时 $p_4 < 1001 < 17^3 \Rightarrow c_4 \le 2$ 且 $11^{c_2} < 7 \cdot 13 \cdot 1001 = 91091 < 11^5 \Rightarrow c_2 \le 4$ ，但 $\frac{2}{3} + \frac{4}{11} + \frac{5}{13} + \frac{2}{17} < 2$ 。
  - $(5, 11)$ ：由 (3) 得 $p_3 < 29 \Rightarrow p_3 \le 23$ ；$p_4 < 11 \cdot 11 \cdot 23 = 2783 < 17^3 \Rightarrow c_4 \le 2$ ；$11^{c_2} < 11 \cdot 23 \cdot 2783 = 704099 < 11^6 \Rightarrow c_2 \le 5$ ，但 $\frac{4}{5} + \frac{5}{11} + \frac{5}{13} + \frac{2}{17} < 2$ 。
  - $(7, 11)$ ：由 (3) 得 $p_3 < 37 \Rightarrow p_3 \le 31$ ；若 $p_3 \ge 17$ 则 $p_4 < 15 \cdot 11 \cdot 31 = 5115 < 19^3$ ，若 $p_3 = 13$ 则 $p_4 < 15 \cdot 11 \cdot 13 = 2145 < 17^3$ ，总有 $c_4 \le 2$ ；且 $11^{c_2} < 15 \cdot 31 \cdot 5115 = 2378475 < 11^7 \Rightarrow c_2 \le 6$ ，但 $\frac{6}{7} + \frac{6}{11} + \frac{5}{13} + \frac{2}{17} < 2$ 。

- **情形 C（ $p_1 \ge 3, p_2 \le 7$ ）**：只剩 $(3, 7)$ 、 $(5, 7)$ 、 $(3, 5)$ 三对：
  - $(3, 7)$ ：由 (3) 得 $p_3 < 17 \Rightarrow p_3 \in \lbrace 11, 13 \rbrace$ 。$p_3 = 13$ 时 $p_4 < 637 < 17^3 \Rightarrow c_4 \le 2$ ，$13^{c_3} < 7 \cdot 7 \cdot 637 = 31213 < 13^5 \Rightarrow c_3 \le 4$ ，但 $\frac{4}{13} + \frac{2}{17} < \frac{1}{3} + \frac{1}{7}$ 。$p_3 = 11$ 时 $p_4 < 539 < 13^3 \Rightarrow c_4 \le 2$ ，$11^{c_3} < 26411 < 11^5 \Rightarrow c_3 \le 4$ ；若 $p_4 \ge 29$ 则 $29^2 > 539 \Rightarrow c_4 = 1$ 而 $\frac{4}{11} + \frac{1}{29} < \frac{1}{3} + \frac{1}{7}$ ；若 $p_4 \le 23$ 则 $11^{c_3} < 7 \cdot 7 \cdot 23 = 1127 < 11^3 \Rightarrow c_3 \le 2$ 而 $\frac{2}{11} + \frac{2}{13} < \frac{1}{3} + \frac{1}{7}$ 。
  - $(5, 7)$ ：由 (3) 得 $p_3 \le 23$ 。
    - $p_3 \in \lbrace 17, 19, 23 \rbrace$ ：$p_4 < 11 \cdot 7 \cdot 23 = 1771 < 19^3 \Rightarrow c_4 \le 2$ ，$p_3^{c_3} < 11 \cdot 7 \cdot 1771 = 136367 < 17^5 \Rightarrow c_3 \le 4$ ，但 $\frac{4}{17} + \frac{2}{19} < \frac{1}{5} + \frac{1}{7}$ 。
    - $p_3 = 13$ ：$p_4 < 1001 < 17^3 \Rightarrow c_4 \le 2$ ，$13^{c_3} < 77077 < 13^5 \Rightarrow c_3 \le 4$ 。若 $p_4 \ge 37$ 则 $c_4 = 1$ 而 $\frac{4}{13} + \frac{1}{37} < \frac{1}{5} + \frac{1}{7}$ ；若 $19 \le p_4 \le 31$ 则 $13^{c_3} < 77 \cdot 31 = 2387 < 13^4 \Rightarrow c_3 \le 3$ 而 $\frac{3}{13} + \frac{2}{19} < \frac{1}{5} + \frac{1}{7}$ ；若 $p_4 = 17$ 则 $13^{c_3} < 77 \cdot 17 = 1309 < 13^3 \Rightarrow c_3 \le 2$ 而 $\frac{2}{13} + \frac{2}{17} < \frac{1}{5} + \frac{1}{7}$ 。
    - $p_3 = 11$ （三元组 $(5, 7, 11)$ ）：$p_4 < 847 < 13^3 \Rightarrow c_4 \le 2$ ，$11^{c_3} < 65219 < 11^5 \Rightarrow c_3 \le 4$ ；再用 (2') 收紧得 $p_4 \le 673$ 。若 $p_4 \ge 29$ 则 $29^2 > 673 \Rightarrow c_4 = 1$ ，对 $p_2 = 7$ 用 (2') 得 $7^{c_2} \le 64 \cdot 673 + 55 = 43127 < 7^6 \Rightarrow c_2 \le 5$ ，但 $\frac{4}{5} + \frac{5}{7} + \frac{4}{11} + \frac{1}{29} < 2$ ；若 $p_4 \le 23$ 则 $7^{c_2} \le 64 \cdot 23 + 55 = 1527 < 7^4 \Rightarrow c_2 \le 3$ ，但 $\frac{4}{5} + \frac{3}{7} + \frac{4}{11} + \frac{2}{13} < 2$ 。
  - $(3, 5)$ ：由 (3) 得 $p_3 < 15 \Rightarrow p_3 \in \lbrace 7, 11, 13 \rbrace$ 。$p_3 = 13$ 时 $p_4 < 455 < 17^3 \Rightarrow c_4 \le 2$ 而 $\frac{5}{13} + \frac{2}{17} < \frac{1}{3} + \frac{1}{5}$ ；$p_3 = 11$ 时 $p_4 < 385 < 13^3 \Rightarrow c_4 \le 2$ 且 $11^{c_3} < 13475 < 11^4 \Rightarrow c_3 \le 3$ 而 $\frac{3}{11} + \frac{2}{13} < \frac{1}{3} + \frac{1}{5}$ 。只剩最后一组 **$(3, 5, 7)$**：
    - 由 (2') 得 $p_4 \le 209 < 11^3$ ，故 $c_4 \le 2$ ，且 $p_4 \ge 17$ 时因 $17^2 = 289 > 209$ 必有 $c_4 = 1$ 。
    - 若 $p_4 \in \lbrace 11, 13 \rbrace$ ：由 (2') 得 $7^{c_3} \le 22 \cdot 13 + 15 = 301 < 7^3 \Rightarrow c_3 \le 2$ ，但 $\frac{2}{3} + \frac{4}{5} + \frac{2}{7} + \frac{2}{11} < 2$ 。
    - 若 $17 \le p_4 \le 209$ （ $c_4 = 1$ ）：由 (2') 得 $B_3 \le 22 p_4 + 15 \le 4613 < 2 \cdot 7^4 = 4802$ ，故 $c_3 \le 4$ 。若 $c_3 \le 3$ 则 $\frac{2}{3} + \frac{4}{5} + \frac{3}{7} + \frac{1}{17} < 2$ ，矛盾；故必有 $c_3 = 4$ 且 $7^4 = 2401 \mid B_3$ 。结合 $B_3 < 2 \cdot 2401$ 得精确等式 $B_3 = 2401$ 。因为 $\omega(n_j) \le 2$ 时 $B_3 \le 4 p_4 + 5 \le 841 < 2401$ ，故必有 $\operatorname{supp}(n_j) = \lbrace 3, 5, p_4 \rbrace$ 且 $e_4 = 1$ ，即
      $$(5 e_3 + 3 e_5) p_4 + 15 = 2401 \implies (5 e_3 + 3 e_5) p_4 = 2386 = 2 \cdot 1193.$$
      由于 $1193$ 是素数，而 $17 \le p_4 \le 209$ ，不可能有 $p_4 \mid 2386$ ，矛盾！

所有情形穷尽，定理 7.7 得证。∎

**计算证据**（`../scripts/four_prime_sets.py`）：素数 $\le 500$ 的全部 3,183,545 个 4 元集合无循环（轨道最长 5 步），与定理 7.7 完全一致。

**下一步.** 桥 B 的前沿已推进到 $\lvert S \rvert = 5$ 以及无固定 $S$ 限制的 $\omega \le 3$ 类（后者尚不能用引理 7.4 直接封顶最大素数，需借助主路线 C 的凸势能银行或广义块下降）。

## 8. 阶段 2：从非平凡循环到约化循环（`ReducedCycle`）

这一节对应 [ROADMAP.md](../ROADMAP.md) 第 2 部分的**阶段 2**，把那里的 (C1)–(C4) 逐条证明出来。证明只用到第 1–4 节和第 7 节，都是无条件的。

**定理 8.1（主归约）** 设 `no_nontrivial_cycles` 不成立，即存在 $n$ 和 $k \ge 1$ 使 $n^{(k)} = n$ 但 $n' \ne n$。那么存在 $k_0 \ge 2$ 和序列 $n_0, \dots, n_{k_0 - 1}$（下标取模 $k_0$），满足 $n_{i+1} = n_i'$、各 $n_i$ 互不相同，并且下列 (C0)–(C4) 全部成立。记 $S = \bigcup_i \operatorname{supp}(n_i)$，$R_i = \operatorname{rad}(n_i)$，$u_i = n_i / R_i$，$B_i = T(n_i) = \sum_{p \mid n_i} v_p(n_i)\, R_i / p$（引理 1.2），$k = k_0$。

- **(C0) 非退化**：每个 $n_i \ge 2$，没有 $n_i$ 是不动点，$L(n_i) > 0$。
- **(C1) 赋值封顶与步降**：对所有 $i, p$，$v_p(n_i) \le \min(p, k) - 1$；$v_p(n_i) > 0 \Rightarrow v_p(n_{i+1}) = v_p(n_i) - 1$；$\gcd(n_0, \dots, n_{k-1}) = 1$。
- **(C2) 根基-余部分解**：$n_{i+1} = u_i B_i$，$\gcd(B_i, n_i) = 1$，$B_i \ge 2$。
- **(C3) 有限支撑与真子集**：$S$ 有限；$\operatorname{supp}(B_i) = \operatorname{supp}(n_{i+1}) \setminus \operatorname{supp}(n_i) \subseteq S \setminus \operatorname{supp}(n_i)$；$\operatorname{supp}(n_i) \subsetneq S$；$\lvert S \rvert \ge 5$（由定理 7.7），且某个 $\omega(n_i) \ge 3$（由定理 7.2）。
- **(C4) 完全加性守恒**：对任意完全加性 $f : \mathbb{N}^+ \to \mathbb{R}$（即 $f(ab) = f(a) + f(b)$），$\sum_i f(B_i) = \sum_i f(R_i)$。特别地 $\prod_i L(n_i) = 1$，$\sum_i L(n_i) > k$，$\sum_i \Omega(B_i) = \sum_i \omega(n_i)$，$\sum_i v_p(B_i) = \#\{i : p \mid n_i\}$，并且 $\sum_{p \in S} \min(p-1, k-1)/p > 2$。

*证明.*

**取最小周期。** 令 $k_0$ 为满足 $n^{(j)} = n$ 的最小正整数 $j$（$k$ 满足条件，所以存在）。$k_0 = 1$ 就是 $n' = n$，与假设矛盾，所以 $k_0 \ge 2$。令 $n_i = n^{(i)}$。若 $n_i = n_j$（$0 \le i < j < k_0$），则 $n^{(k_0 - j + i)} = n^{(k_0)} = n$，而 $0 < k_0 - j + i < k_0$，与最小性矛盾，所以各 $n_i$ 互不相同。

**(C0).** 若某个 $n_i$ 是不动点，则从它开始的轨道恒为 $n_i$，于是 $n = n_{k_0} = n_i$，$n$ 本身是不动点，矛盾。若某个 $n_i \le 1$，则 $n_{i+1} = 0$，而 $0$ 是不动点，矛盾。所以 $n_i \ge 2$，$L(n_i) = \sum v_p/p > 0$。

**(C1).** 若 $p^p \mid n_i$：$n_i = p^p$ 是不动点，已排除；$n_i = p^p c$，$c \ge 2$ 时由定理 3.1 轨道严格递增，回不到 $n_i$，矛盾。所以 $v_p(n_i) < p$。其余部分就是定理 4.1 和推论 4.2(a)。

**(C2).** 由 (C1)，$n_i$ 的每个指数满足 $1 \le e_p < p$，故 $p \nmid e_p$。引理 1.2 给出 $n_{i+1} = u_i B_i$ 与 $\gcd(B_i, R_i) = 1$，即 $\gcd(B_i, n_i) = 1$。若 $B_i = 1$，则只能是 $n_i$ 为素数（$\omega(n_i) \ge 2$ 时 $B_i$ 至少是两个正整数之和；$n_i = p^e$ 时 $B_i = e$，$e = 1$），于是 $n_{i+1} = 1$，与 (C0) 矛盾。所以 $B_i \ge 2$。

**(C3).** $S$ 是有限个正整数的素因子之并，有限。由 $n_{i+1} = u_i B_i$ 且 $\gcd(B_i, R_i) = 1$，$\operatorname{supp}(B_i)$ 恰好是 $n_{i+1}$ 中不整除 $n_i$ 的素数，包含于 $S \setminus \operatorname{supp}(n_i)$。若 $\operatorname{supp}(n_i) = S$，则 $\operatorname{supp}(B_i) = \emptyset$，$B_i = 1$，与 (C2) 矛盾；所以 $\operatorname{supp}(n_i) \subsetneq S$。由定理 7.2 必有 $\lvert S \rvert \ge 4$ 且某个 $\omega(n_i) \ge 3$；再由定理 7.7 排除 $\lvert S \rvert = 4$，得 $\lvert S \rvert \ge 5$。

**(C4).** $f$ 完全加性，所以 $f(n_{i+1}) - f(n_i) = f(u_i B_i) - f(u_i R_i) = f(B_i) - f(R_i)$。对 $i = 0, \dots, k-1$ 求和，左边因为 $n_k = n_0$ 而望远镜相消为 $0$。取 $f = \log$：$\sum_i \log(B_i / R_i) = 0$，而 $B_i / R_i = L(n_i)$，故 $\prod_i L(n_i) = 1$。由 (C0)，$L(n_i) = 1$ 意味着 $n_{i+1} = n_i$，不可能，所以 $L(n_i)$ 都是正数且不全为 $1$，严格 AM-GM 给出 $\sum_i L(n_i) > k$。取 $f = \Omega$：$\Omega(R_i) = \omega(n_i)$。取 $f = v_p$：$v_p(R_i) = [p \mid n_i]$。最后一条是定理 4.3(3)。∎

**说明.**

1. 反过来，任何满足 $n_{i+1} = n_i'$ 且 $k_0 \ge 2$ 的循环都给出 `no_nontrivial_cycles` 的反例，所以定理 8.1 是等价的归约：证明不存在满足 (C0)–(C4) 的序列，就证明了 Conjecture 3。
2. (C4) 中 $f = L$（也是完全加性的）给出 $\sum_i L(B_i) = \sum_i L(R_i) = \sum_i \sum_{p \mid n_i} 1/p$。
3. 计算结果（computations.md）还可以加上：$\min_i n_i > 10^9$，$\max S \ge 53$。这些不是证明的一部分，只用来排除小情形。
4. 形式化时，(C0)–(C3) 只需要第 1–4 节的初等引理；(C3) 中 $\lvert S \rvert \ge 4$ 一条需要第 7 节，可以先只陈述 $\lvert S \rvert \ge 2$（只用 (C2)）。

## 9. 对外部分析的核验结论

| 论断 | 结论 |
| --- | --- |
| 2-循环中 $n, m$ 无平方因子且互素 | ✅ 正确（推论 4.2(c)、引理 5.1） |
| 2-循环 ⇔ 不交素数集的 $(\sum 1/p)(\sum 1/q) = 1$ | ✅ 正确（定理 5.2） |
| $\omega(nm) \ge 59$，$nm \ge 277\#$，$\max > 2.96 \times 10^{56}$，$\min > 2.16 \times 10^{56}$ | ✅ 数值独立重算一致（定理 5.3） |
| $\sum L(n_i) > k$，赋值由下降段组成，$k = 3$ 的三种模式 | ✅ 正确（定理 4.1、4.3） |
| 奇数 $n$ 时 $\omega(n) \ge 9$；$2 \mid m$ 时 $\omega(n) \ge 10$ | ✅ 正确（命题 5.4） |
| $|S| = 2$ 子导数三分律与无循环 | ✅ 无循环部分正确（定理 6.5）；三分律的论证思路成立，细节这里没有逐条重写 |
| $m$ 半素数、$q_1 = 3$ 时需要素数到 $\sim 2 \times 10^9$ | ⚠️ 量级合理（去掉 3 后需倒数和 $> 2$ 以上），但没有逐位核对 |
| $k = 3$ 时 $\max n_i \gtrsim 10^{4.3}$，$k \ge 4$ 时 $\gtrsim 10^{2.8}$ | ⚠️ 未核验 |
| 补充文献（Haukkanen–Merikoski–Tossavainen、Grau–Oller-Marcén 等） | ⚠️ 未逐篇核对，列在 literature.md 的"待核对"部分 |

## 10. 还没解决的部分与下一步

1. **2-循环（Conjecture 4）**：目前只有规模下界。最有希望的是按 $\omega(m)$ 分情况，用 Giuga 数研究中的方法（Borwein 等人的分支定界）处理命题 5.5 型的方程。
2. **$\omega \le 3$ / $|S| = 4$（桥 B 的下一级）**：定理 7.2 的“上升步配前驱”论证在这里失效。43-光滑盒中，$3 \cdot 7^6 \to 5^2 \cdot 7^5$ 两步的 $L$ 分别是 $1.190$ 和 $1.114$，乘积大于 1；若只要求每个元素 $\omega \le 3$，还有 $2 \cdot 5 \cdot 31^{29} \to 3 \cdot 13^2 \cdot 31^{28}$（乘积 $2.27$）。原因是高次幂 $x^c$ 可以在多步里一直把 $L$ 撑在 1 以上。需要按整段游程算账：$x^c$ 被创造时要求前驱的根基大于 $x^c/3$。
3. **$k \ge 3$**：定理 4.3 的约束很弱，需要利用"跳跃"的同余条件（$p \nmid n_i$ 但 $p^e \mid T(n_i)$）。
4. **Lean 形式化**：Layer 0（L0.1–L0.14）、阶段 2 `ReducedCycle`、Road C 四条精确 Farkas No-Go 定理（C.1、C.3、C.4、C.5）以及 2-循环模 4 / 模 3 / 半素数 / 三素数障碍定理（5.6–5.10）已全部在 Lean 4 中零 `sorry` 证完。

### 补记：$\omega \le 3$ 类单步势函数精确 No-Go 定理（C.4 & C.5）[新，Lean 已证：`NoGoPotentials.lean`]

1. **定理 C.4（7 边线性 $\omega \le 3$ No-Go）**：在素数 $\le 13$ 上存在 7 条满足 $\omega(n), \omega(n') \le 3$ 的约化边（重数 $(10, 5, 4, 4, 3, 2, 1)$，总和 29），所有素数总指数两端完全平衡，证伪 $\omega \le 3$ 上任何完全加性单步势函数。
2. **定理 C.5（62 边银行 + $\alpha(\omega)$ 的 $\omega \le 3$ No-Go）**：虽然纯光滑盒 $\mathcal{B}(X)$ 在 $X \le 127$（31,823 条边）上因无法在 $B(n)$ 内构造 $7^6$ 而使 `bank` LP 呈现假性可行，但引入中继素数（核心催化边 $3^2 \cdot 5^4 \cdot 5347 \mapsto 3 \cdot 5^3 \cdot 7^6$，满足 $22 \cdot 5347 + 15 = 117649 = 7^6$）后，提取出 62 条 $\omega \in \{2, 3\}$ 的约化边（涉及 61 个素数幂、47 个素数 $\le 5347$，总重数 $463{,}899$，零空间维数 1），同时精确平衡所有 61 个素数幂 $(p, e)$ 与全部 $\omega$-指示器（1, 2, 3）。由此证伪 $\omega \le 3$ 上任何形如 $\Phi(n) = \alpha(\omega(n)) + \sum_{p \mid n} w(p, v_p(n))$ 的单步势函数。∎
