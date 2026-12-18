# 十三点覆币定理的 Lean 4 证明

任意给定欧氏平面上的十三个点，可以选出至多十三个半径为 1 的闭圆盘，使每个点严格落在某个圆盘内部，且不同圆盘两两没有公共点。允许输入重合，点集直径任意。

**主入口** 是 [Inaba13.lean](Inaba13.lean) 的 `Inaba13.thirteen_plane`。下面是原文件中结论的完整类型。除点列 `p` 外，不需要给出数值表、直径上界、一般位置假设或互异性证明。

```lean
theorem thirteen_plane (p : Fin 13 → EuclideanSpace ℝ (Fin 2)) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card ≤ 13 ∧
      (C : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun c => Metric.closedBall c 1) ∧
      ∀ i, ∃ c ∈ C, dist (p i) c < 1
```

同一文件中的 `cover_plane` 给出更强的定量结论。对点数至多为 13 的有限集合 $s$，可以选择不超过 $|s|$ 个圆心，任意两个不同圆心的距离至少为 $2+10^{-7}$，每个输入点到所选圆心的距离严格小于 $1-5\cdot10^{-8}$。因此圆盘即使计入边界也不相交。

另一条证明从 [Inaba13/Many/Main.lean](Inaba13/Many/Main.lean) 的 `Inaba13.Many.plane` 进入。它合并多个点对的联合事件，并直接给出上述间隙。**两条路线都已经消去旧表格假设**。第二条共用第一条的积分证书，把任意直径下的修正抽样通过率下界提高到 $0.010573$。

- [复核摘要](verification/SUMMARY.md) 汇总主定理的精确类型、公理检查、干净构建和内核重放结果。
- [二十三页图解](notes/inaba13.pdf) 逐步给出从随机平移到数值证书的推导。对应的排版和插图源码在 [notes](notes/)。
- [数学与概率推导](PROOF.md) 解释分数的设计、近邻计数、均值界和三种随机实验，列出对应引理。
- [多点修正与加强证明](HIGHER.md) 给出四档角度、多个交集的同时扣分，以及新的通过率下界。
- [证书与信任范围](VERIFICATION.md) 说明怎样把积分不等式交给 Lean 内核，怎样从源码复核，怎样读日志。
- [有理点示例](examples/README.md) 演示对一组给定的点生成并核对实际圆心。

## 先看清原来的缺口

旧命题 `thirteen_of_table` 仍有一个名为 `TableBounds` 的参数。它描述原网格上的八组具体上界。这里没有声称证明了那张表。旧接口保留在 [Certificate.lean](Inaba13/Certificate.lean) 和主文件末尾，便于比较。

新证明把临界距离的点对连成图。设 $D$ 为有向临界边数，$M$ 为计入自身的有向近邻数。由平面上不存在四个点两两处在临界距离可得 $3D\le2M$。这允许把较远点对的积分上界放宽，使用一张更小的网格。新的连续半径估计 `Fast.all_radii : Wide.Estimate` 是 [Ledger.lean](Inaba13/Ledger.lean) 的**已证定理**。它与 [Neighbors.lean](Inaba13/Neighbors.lean) 的图论界一起构成无条件证明。

```text
积分上界的证明 + 329 个数值模块 → Fast.all_radii
Fast.all_radii + Fine.base + Wide.count → Wide.cover → cover_le_thirteen
cover_le_thirteen → thirteen → thirteen_plane
Fast.all_radii + 两点同时落入空隙的下界 → thirteen_moment → 更强的概率界
截断期望界 + 修正平移与缩放 → cover_with_margin → cover_plane
Fast.all_radii + 多点扣分 + 行估计 → Many.main_bound → Many.sampler → Many.plane
```

## 复核

使用 `lean-toolchain` 锁定的 Lean 4.24.0、`lake-manifest.json` 锁定的 Mathlib 和 Bash。在工程根目录运行下列命令。使用 elan 时先让 `lean` 和 `lake` 出现在 `PATH` 中。分发包不包含工具链、第三方依赖或本工程的二进制缓存。

**只需 Lean 的小例子** 可直接运行。

```bash
lean Mini.lean
```

它验证公共项的 1,920 个梯形、首个圆环的 108 个方向与 26 个代表点、三次故意破坏输入的拒绝测试，以及具体 13 点实例的整数证书。这里检查的是计算部分。后面的命令还会复核实分析和几何上的正确性。

**首个完整圆环** 的核验需要 Mathlib。`fetch.sh` 用工程清单取得依赖，并请求所需的 Mathlib 缓存。

```bash
bash fetch.sh
bash quick.sh
```

**核对无条件命题** 可以直接看 [Target.lean](audit/Target.lean) 和 [Bind.lean](audit/Bind.lean)。在 `fetch.sh` 之后运行下面的脚本。首次运行需要构建证明，已有构建结果时只需核对类型和公理。

```bash
bash audit/target.sh
```

脚本首先把本工程的库移出 Lean 搜索路径，只用 Mathlib 写定目标类型。然后再引入工程，把两个十三点定理和两个有限集版本分别赋给这些类型。还有一项对照测试，只有旧的条件定理**不能**直接证明无条件命题、新的定理**能**证明它时才通过。详见[实际输出](verification/target.log)。

**全量复核** 运行下面的命令。首次从源码重建和内核重放都是小时级工作。内存有限时请保留单线程设置。脚本遇到错误立即退出。

```bash
LEAN_NUM_THREADS=1 bash verify.sh
LEAN_NUM_THREADS=1 bash higher.sh
```

第一条命令依次执行基础工程构建、公理审计、证明项依赖检查、小样本回归、算例验证和内核重放。重放以仅含外部依赖的环境为起点，逐个检查基础工程的声明。详见 [Replay.lean](Replay.lean)。单独执行 `lake build` 只完成构建步骤。第二条命令构建多点修正的四个附加模块，再从源码编译一次并在基础工程之上重放。本次长任务中运行环境曾中断，保留了[首次构建、审计与部分重放日志](verification/lean.log)。恢复后按模块分段复核。另附[完整分段重放日志](verification/replay.log)、[清空项目缓存后的重建记录](verification/clean.log)和[加强版日志](verification/higher.log)。

**长任务的恢复选项** 如果运行时间受限，可在 `lake build` 后选用 `python3 -B audit/replay.py` 逐段进行同样的内核重放。中断后运行 `python3 -B audit/replay.py --resume 之前输出的工作目录路径`，未完成的段会重新计算。这项功能只应信任自己保留的本地工作目录。详见[分段检查与日志说明](VERIFICATION.md)。

计算证书作为 Lean 源码随附。正常复核不需要 C++、Python、GMP 或任何外部数值结果。以下可选命令分别独立重算全部角度和、重制两类证书并逐字节比较、检查单文件演示来源以及运行算例测试。

```bash
python3 -B certificates/crosscheck.py
bash certificates/cone.sh
bash certificates/fast/regenerate.sh
python3 examples/mini.py
python3 -B examples/test_example.py
```

## 选择对应的结论

下表中的名称都在 `Inaba13` 命名空间中。几何结论与随机算法的成功下界是两个不同问题。

| 定理 | 用途 |
| --- | --- |
| `Many.plane` | 由多点修正直接推出十三点平面定理和统一间隙，导入 `Inaba13.Many.Main` |
| `Many.probability` | 直径至多 48 时，好角度占比大于 0.00970899，原始抽样直接成功率大于 $2.309\cdot10^{-8}$ |
| `Many.one_group`、`Many.close_group` | 单组实验的下界，后者用于十三点都有近邻的情形 |
| `Many.direct_sampler` | 分组后不修正，任意直径，联合抽样通过率大于 $3.859\cdot10^{-8}$ |
| `Many.sampler`、`Many.repeated` | 分组并允许每组至多一次修正，单轮通过率大于 0.010573，独立重复 1,024 轮至少一次通过的概率大于 0.9999812 |
| `thirteen_plane` | 原题的实欧氏平面版本，接受有重复的点列 |
| `cover_plane` | 至多十三个点的集合，给出统一间隙 |
| `thirteen`、`cover_le_thirteen` | 在复平面中表述，`thirteen` 还要求闭圆盘两两不交 |
| `thirteen_moment` | 直径至多 48 且 $2\le n\le13$ 个互异点时，截断分数的期望小于 $0.99366(n-1)$，低分概率大于 0.00634 |
| `thirteen_probability` | 直径至多 48 时，好角度占比大于 0.00634，一次原始联合抽样直接成功率大于 $1.08\cdot10^{-8}$ |
| `probability_with_margin` | 同样的直径条件下，覆盖半径收紧到 $1-10^{-10}$，直接成功率仍大于 $7.68\cdot10^{-9}$ |
| `thirteen_grouped`、`thirteen_sampler` | 任意直径下先分组，共用角度或按指定分布取角度，每组独立平移 |
| `thirteen_repaired` | 任意直径下，共用角度，每组允许至多一次指定的修正，成功率大于 0.0029574 |
| `thirteen_repeated` | 独立重复上述修正实验 4,096 次，至少一次通过的概率大于 0.9999946 |
| `thirteen_grid` | 输入仍可取任意实点，圆心坐标可取 $10^{-8}$ 的整数倍 |
| `thirteen_rational`、`thirteen_solve` | 有理点的整数证书存在性与有限搜索正确性，要求公共分母为正 |
| `Witness.check_iff`、`Witness.counted` | 给定证书的整数检验与几何解释，独立于大规模积分证书 |

概率界针对在实数上定义的理想连续实验。示例程序使用浮点数寻找候选，最终审查使用整数。Lean 中 `Witness.solve` 的保底枚举虽然有终止证明，最坏规模达 $(200000001)^{2n}$，并不适合实际搜索。

## 文件校验与图解再生成

源文件和日志的 SHA-256 清单可用 `sha256sum --check --quiet SHA256SUMS` 复核。清单用于查验拷贝完整性，证明的有效性由 Lean 检查。需要重制图解时，安装 Python 3、ReportLab、XeLaTeX、fontconfig、DejaVu Sans 和 Noto CJK 字体，在工程根目录执行 `python3 notes/build.py`。

最远点分区和旋转平均的思路来自研究原稿所引的 Pierre Perrault 十二点预印本（原稿列为 arXiv:2612.16399）。这里不以十二点结论为前提，也不就文献优先权作判断。
