# 证明路线图：前 $n$ 个素数和的表出猜想（OEIS A007504）

**状态**：占位符（尚未开工）

**目标定理**（[`SumsOfPrimeSums.lean`](SumsOfPrimeSums.lean)）：

```lean
theorem sun_conjecture (n : ℕ) (hn : 5340 ≤ n) :
    ∃ i j k, 0 < i ∧ 0 < j ∧ 0 < k ∧ n = primeSum i + primeSum j + 2 * primeSum k
```

**猜想**（孙智伟 / Zhi-Wei Sun）：记 $S(m)$ 为前 $m$ 个素数之和，则每个整数 $n \ge 5340$ 都可表示为 $S(i) + S(j) + 2 S(k)$ （ $i, j, k > 0$ ）。

---

## 计划章节（待补充）

* **核心障碍与文献综述**：*开工后补充。*
* **攻关路线**：*开工后补充。*
* **Lean 4 阶段目标**：*开工后补充。*

---

## 进度批注（Progress Log）

> 每次对该问题的更新都应同步刷新阶段状态，并在下方追加带日期的批注。

* **2026-12-17**：建立占位路线图，对应 [`SumsOfPrimeSums.lean`](SumsOfPrimeSums.lean) 中已陈述的主猜想 `sun_conjecture`。
* **2026-12-18**：统一转为中文并校验公式格式。
