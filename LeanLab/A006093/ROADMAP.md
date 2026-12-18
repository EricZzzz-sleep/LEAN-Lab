# 证明路线图：连续素数 `1 / (p - 1)` 之和两两互异（OEIS A006093）

**状态**：占位符（尚未开工）

**目标定理**（[`PrimeReciprocalSums.lean`](PrimeReciprocalSums.lean)）：

```lean
theorem recipSum_eq_iff {i j s t : ℕ} (hij : i ≤ j) (hst : s ≤ t)
    (h : recipSum i j = recipSum s t) : i = s ∧ j = t
```

**猜想**（孙智伟 / Zhi-Wei Sun）：对所有满足 $s \le t$ 的下标区间，连续素数和

$$
\sum_{k = s}^{t} \frac{1}{p_k - 1}
$$

两两互异。

---

## 计划章节（待补充）

* **核心障碍与文献综述**：*开工后补充。*
* **攻关路线**：*开工后补充。*
* **Lean 4 阶段目标**：*开工后补充。*

---

## 进度批注（Progress Log）

> 每次对该问题的更新都应同步刷新阶段状态，并在下方追加带日期的批注。

* **2026-12-17**：建立占位路线图，对应 [`PrimeReciprocalSums.lean`](PrimeReciprocalSums.lean) 中已陈述的主猜想 `recipSum_eq_iff`。
* **2026-12-18**：统一转为中文并校验公式格式。
