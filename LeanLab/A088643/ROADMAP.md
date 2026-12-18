# 证明路线图：贪心素数和行是排列（OEIS A088643）

**状态**：占位符（尚未开工）

**目标定理**（[`PrimeSumRows.lean`](PrimeSumRows.lean)）：

```lean
theorem row_perm (n : ℕ) (hn : 1 ≤ n) : (row n).Perm (List.range' 1 n)
```

**猜想**：对任意 $n \ge 1$ ，从 $n$ 出发贪心构造第 $n$ 行——每一步选取尚未出现且使 $m + \text{prev}$ 为素数的最大 $m \in \lbrace 1, \dots, n - 1 \rbrace$ ——最终总能得到 $\lbrace 1, \dots, n \rbrace$ 的一个排列。

---

## 计划章节（待补充）

* **核心障碍与文献综述**：*开工后补充。*
* **攻关路线**：*开工后补充。*
* **Lean 4 阶段目标**：*开工后补充。*

---

## 进度批注（Progress Log）

> 每次对该问题的更新都应同步刷新阶段状态，并在下方追加带日期的批注。

* **2026-12-17**：建立占位路线图，对应 [`PrimeSumRows.lean`](PrimeSumRows.lean) 中已陈述的主猜想 `row_perm` 及 $n \le 150$ 的 `#guard` 检验。
* **2026-12-18**：统一转为中文并校验公式格式。
