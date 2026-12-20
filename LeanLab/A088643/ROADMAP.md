# 证明路线图：贪心素数和行是排列（OEIS A088643）

**状态**：🧩 已在 Lean 中把猜想约化为“首块闭合引理”（约化本身 0 `sorry`）；首块闭合引理仍是开放问题。

**目标定理**（[`PrimeSumRows.lean`](PrimeSumRows.lean)）：

```lean
theorem row_perm (n : ℕ) (hn : 1 ≤ n) : (row n).Perm (List.range' 1 n)
```

**猜想**：对任意 $n \ge 1$ ，从 $n$ 出发贪心构造第 $n$ 行——每一步选取尚未出现且使 $m + \text{prev}$ 为素数的最大 $m \in \lbrace 1, \dots, n - 1 \rbrace$ ——最终总能得到 $\lbrace 1, \dots, n \rbrace$ 的一个排列。

---

## 1. 文献现状

* 序列由 N. J. A. Sloane 于 2003 年收录，来源是 J. W. Roche 1998 年在 *Mathematics Teacher* 91 上关于 Kenney–Bezuszka “Calendar problem 12” 的来信。
* OEIS 记载猜想已验证到 $n \le 400000$ 。
* M. F. Hasler（2021）：倒读各行收敛到 A132075（而非 A055265）；$n > 500$ 的各行与 A055265 恰有 7 个公共尾项。
* P. Munn（2021）：“倒读各行收敛”与“A132075 无穷”都没有已知证明，且互不蕴含。
* 未找到 OEIS 以外研究此问题的论文，也没有任何部分结果。

## 2. 核心结构：块分解

**观察**（$n \le 20000$ 全部成立，无例外）：每一行都可写成

$$\text{row}(n) = B \mathbin{+\!\!+} \text{row}(k - 1),$$

其中首块 $B$ 是区间 $\lbrace k, \dots, n \rbrace$ 的一个排列，且 $B$ 的末项 $x$ 满足 $x + (k - 1)$ 为素数。原因：块走完后，可用数恰为 $\lbrace 1, \dots, k - 1 \rbrace$ ，贪心选出最大的 $k - 1$ ，此后的状态与第 $k - 1$ 行完全相同。

例：第 50 行前 18 项是 $\lbrace 33, \dots, 50 \rbrace$ 的排列，之后正是第 32 行。

首块长度统计（ $n \le 20000$ ）：中位数在 $100 \le n < 1000$ 时为 13，在 $5000 \le n \le 20000$ 时为 33；最长 2269（ $n = 13864$ ）；块长 / $n$ 在 $n \ge 5000$ 时不超过 0.21。

## 3. 攻关路线

1. ✅ **约化定理**（[`BlockReduction.lean`](BlockReduction.lean)）：若每个 $1 \le m \le n$ 的行都有闭合首块，则第 $n$ 行是排列。
2. ⬜ **证书式验证**：对每个 $n \le N$ 只检查首块（ `ClosesAt n L k` 可判定，只需模拟 $L$ 步），结合约化定理得到“ `row_perm` 对所有 $n \le N$ 成立”。目标 $N \ge 10^4$ ，远超现有 `#guard` 的 150。需要一个对内核友好的素性判定（或 `native_decide`）。
3. ⬜ **首块闭合引理**（开放核心）。纸笔分析见 [`notes/`](notes/README.md)：已归结为“空洞个数上界”，结合末端穷举即可推出猜想；该上界仍开放（[`notes/gap.md`](notes/gap.md)）。原说明：：对一切 $n \ge 2$ ，第 $n$ 行存在闭合首块。贪心在块内的行为取决于 $[2k, 2n]$ 中素数的细致分布，难度预计与短区间素数分布问题同级。可先研究块的结构（块长与素数间隙的关系、块内的“配对”模式），寻找可证的充分条件。

## 4. Lean 4 阶段成果

| 结果 | Lean 名称 | 状态 |
| --- | --- | --- |
| `rowAux` 等于无燃料贪心模型 `greedy` | `rowAux_eq`, `row_eq` | ✅ |
| 有限步运行的拆分与排列不变式 | `greedy_run`, `run_perm` | ✅ |
| 块分解：`row n = B ++ row (k - 1)` | `row_eq_append` | ✅ |
| 约化：首块闭合 ⇒ 排列 | `row_perm_of_closes` | ✅ |
| 主猜想 | `row_perm` | ⬜ |

---

## 进度批注（Progress Log）

> 每次对该问题的更新都应同步刷新阶段状态，并在下方追加带日期的批注。

* **2026-12-17**：建立占位路线图，对应 [`PrimeSumRows.lean`](PrimeSumRows.lean) 中已陈述的主猜想 `row_perm` 及 $n \le 150$ 的 `#guard` 检验。
* **2026-12-18**：统一转为中文并校验公式格式。
* **2026-12-19**：开工。补充文献现状；发现并在 $n \le 20000$ 上验证块分解结构；在 [`BlockReduction.lean`](BlockReduction.lean) 中证明约化定理 `row_perm_of_closes`（0 `sorry`）。下一步：证书式验证 $n \le N$ 。
* **2026-12-20**：纸笔分析与计算证据整理进 [`notes/`](notes/README.md)：引理 1–7（前沿不卡、空洞机会计数、奇偶平衡、下跳条件、挡位空洞、平移引理）、Guth–Maynard 推论、末端约化（前沿 30–37、深度 ≤ 17 的约 340 万个状态全部穷举通过），以及随机图模型中的空洞上界。未解决缺口：空洞个数上界；走不通的路线记录在 [`notes/gap.md`](notes/gap.md)。脚本在 [`scripts/`](scripts/)。
