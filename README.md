# 稻叶直贵覆币问题的十三点情形

[图解 PDF（23 页）](inaba13-verified/notes/inaba13.pdf) · [Lean 4 工程](inaba13-verified/) · [验证摘要](inaba13-verified/verification/SUMMARY.md) · [下载发布包](https://github.com/yuanmingye/math/releases)

**十三点覆币定理**　任给欧氏平面上的十三个点，总能用至多十三个两两不相交的闭单位圆盘覆盖它们，使每个点都严格落在某个圆盘内部。点可以重合，点集的直径没有上限。

**Naoki Inaba’s coin-covering problem, the 13-point case.** Any thirteen points in the Euclidean plane lie in the interiors of at most thirteen pairwise disjoint closed unit disks. The points may coincide, and there is no diameter bound.

## 两条证明

主定理 [`Inaba13.thirteen_plane`](inaba13-verified/Inaba13.lean#L88) 的唯一输入是十三个点组成的序列。证明用[近邻计数](inaba13-verified/Inaba13/Neighbors.lean)和 [Lean 证书给出的积分界](inaba13-verified/Inaba13/Ledger.lean)消去了旧版本需要的数值表假设。详见[数学推导](inaba13-verified/PROOF.md)。

[加强版](inaba13-verified/HIGHER.md)同时考虑多对点落入空隙的事件。它给出两项定量结论。

- [`Inaba13.Many.plane`](inaba13-verified/Inaba13/Many/Main.lean#L141) 保证不同圆心的距离至少为 $2+10^{-7}$，每个点到所选圆心的距离严格小于 $1-5\cdot10^{-8}$。
- [`Inaba13.Many.sampler`](inaba13-verified/Inaba13/Many/Main.lean#L90) 把[修正抽样](inaba13-verified/Inaba13.lean#L179)的单轮通过率下界从 0.29574% 提高到 1.0573%。该概率针对共用旋转角、各组独立平移且每组允许至多一次修正的连续随机实验。

## 查阅证书和日志

| 要核对的内容 | 文件 |
| --- | --- |
| 定理是否还要求额外假设 | [独立目标](inaba13-verified/audit/Target.lean) · [类型匹配](inaba13-verified/audit/Bind.lean) · [检查日志](inaba13-verified/verification/target.log) |
| 证明中使用的整数和计算 | [329 个数值模块](inaba13-verified/Inaba13/Checks/) · [证书生成与交叉检查](inaba13-verified/certificates/) |
| 一个用 12 个圆盘覆盖 13 个有理点的例子 | [点与圆心的整数坐标数据](inaba13-verified/examples/instance.json) · [Lean 证明](inaba13-verified/examples/Instance.lean) · [复核说明](inaba13-verified/examples/) |
| 构建和内核重放 | [干净构建](inaba13-verified/verification/clean.log) · [基础证明分段重放](inaba13-verified/verification/replay.log) · [加强版](inaba13-verified/verification/higher.log) · [全部日志](inaba13-verified/verification/) |

## 从源码复核

工程锁定 [Lean 4.24.0](inaba13-verified/lean-toolchain) 和 [Mathlib 依赖版本](inaba13-verified/lake-manifest.json)。在具备 Bash、Lean 和 Lake 的环境中，从仓库根目录运行以下命令。若已解压发布包并进入工程目录，可跳过第一行。

```bash
cd inaba13-verified
sha256sum --check --quiet SHA256SUMS
bash fetch.sh
export LEAN_NUM_THREADS=1
bash audit/target.sh
bash verify.sh
bash higher.sh
```

SHA-256 清单用于核对文件是否完整。完整构建和内核重放可能耗时数小时。只想先检查小规模计算时，可在工程目录运行 `lean Mini.lean`，无需 Mathlib。更多选项见[工程说明](inaba13-verified/README.md)和[验证范围与分段恢复](inaba13-verified/VERIFICATION.md)。
