# A003415：算术导数无非平凡循环

Ufnarovski–Åhlander 2003 的 Conjecture 3：除不动点 $0$ 和 $p^p$ 外，$n \mapsto n'$ 没有循环。这个猜想仍然开放。这里汇总本项目到目前为止的纸笔证明和计算证据。Lean 形式化在 [`ArithmeticDerivative.lean`](../ArithmeticDerivative.lean)，总体路线图在 [`ROADMAP.md`](../ROADMAP.md)。

| 文件 | 内容 |
| --- | --- |
| [proofs.md](proofs.md) | 已证明的结论：基本引理、不动点、$p^p$ 倍数发散、$k$-循环结构定理、2-循环约束与 $10^{56}$ 下界、有限盒化归，以及**新定理：每个元素至多两个素因子的循环不存在**（推出任意三素数子导数无循环） |
| [computations.md](computations.md) | 计算证据：最小元 $\le 10^9$ 的一般循环穷举、2-循环的素因子个数穷举、光滑盒穷举、$\omega \le 2$ 类穷举 |
| [literature.md](literature.md) | 文献与已知结果 |

脚本在 [`../scripts/`](../scripts/)。

## 目前能说的

- **证明了的：** 任何非平凡循环里，没有元素被 $p^p$ 整除；$v_p(n_i) < \min(p, k)$；各元素的最大公约数为 $1$；不可能所有元素都至多有两个不同素因子（ROADMAP 的 L0.13）。2-循环等价于不交素数集版的 Conjecture 4，且两个元素都 $> 2.16 \times 10^{56}$、合起来至少有 59 个素因子。
- **计算验证了的：** 最小元 $\le 10^9$ 的循环不存在；所有元素都是 47-光滑数的循环不存在（见 computations.md 的最新上限）。
- **还开放的：** 一般的 2-循环（Conjecture 4）、$k \ge 3$ 的循环、整个 Conjecture 3。
