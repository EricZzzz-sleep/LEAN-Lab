# 证明路线图：Seelmann 序列是正整数排列（OEIS A268642）

**状态**：占位符（尚未开工）

**目标定理**（[`Seelmann.lean`](Seelmann.lean)）：

```lean
theorem seelmann_pos (n : ℕ) : 0 < seelmann n
theorem seelmann_injective : Function.Injective seelmann
theorem seelmann_surjective (m : ℕ) (hm : 0 < m) : ∃ n, seelmann n = m
```

**猜想**：从 $a(1) = 1$ 出发，若 $\lceil a(n) / 2 \rceil$ 尚未出现则取 $a(n + 1) = \lceil a(n) / 2 \rceil$ ，否则取 $a(n + 1) = 3 a(n)$ ，则每个正整数恰好出现一次。

---

## 计划章节（待补充）

* **核心障碍与文献综述**：*开工后补充（包括核查 OEIS 中提到的未验证证明）。*
* **攻关路线**：*开工后补充。*
* **Lean 4 阶段目标**：*开工后补充。*

---

## 进度批注（Progress Log）

> 每次对该问题的更新都应同步刷新阶段状态，并在下方追加带日期的批注。

* **2026-12-17**：建立占位路线图，对应 [`Seelmann.lean`](Seelmann.lean) 中已陈述的热身引理 `seelmann_pos` 与主猜想 `seelmann_injective`、`seelmann_surjective`。
* **2026-12-18**：统一转为中文并校验公式格式。
