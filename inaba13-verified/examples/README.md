# 从有理点得到可手算复核的圆心

[points.json](points.json) 给出 13 个点，[instance.json](instance.json) 给出候选圆心，[Instance.lean](Instance.lean) 是这个实例的证明。两个输入点共用同一个圆心，实际使用 12 个不同的圆心。这里证明的是一个可行方案，没有对最少圆盘数作断言。

## 如何使用

在工程根目录运行。只检查这个有理实例时，无需先完成十三点通用定理的大表计算。

```bash
bash fetch.sh
lake build Inaba13.IntSpec
lake env lean examples/Instance.lean
```

`Instance.checked` 用 `decide +kernel` 计算全部整数不等式。`Instance.disk_count` 计算圆心去重后的个数。`Instance.quantitative` 把整数结果译为有间隙的实数距离界。`Instance.covered` 得到至多 12 个两两不交的闭单位圆盘，且每个输入点都严格落在一个圆盘内部。

下面的命令用 Python 3.10 以上的标准库寻找候选。`--lean` 要求目标文件尚不存在，以免覆盖先前的证明。命令中的临时目录是新建的。

```bash
work=$(mktemp -d)
python3 examples/find_cover.py examples/points.json --seed 1 \
    --lean "$work/Trial.lean" > "$work/trial.json"
lake env lean "$work/Trial.lean"
```

也可直接核验随附证书，不做任何随机搜索。

```bash
python3 examples/find_cover.py examples/points.json \
    --certificate examples/instance.json --lean "$work/ReadBack.lean"
cmp "$work/ReadBack.lean" examples/Instance.lean
```

输入格式是含 0 至 13 个坐标对的 JSON 数组，如 `[[0, 0], [2, 0], ["1/3", -0.2]]`。整数、有限十进制数和分数字符串都按精确有理数读入。`--certificate` 会同原始点列逐项比较，核对公共分母、圆心网格分母和圆心数量，再检查几何条件。搜索次数和随机种子不参与数学证明。

## 为什么只需验两条整数不等式

令 $N=100000000$。输入用整数坐标对 $p_i$ 和正的公共分母 $d$ 表示，真实位置是 $p_i/d$。输出数组中第 $i$ 个整数坐标对为 $c_i$，给这个点分配圆心 $c_i/N$。相同的 $c_i$ 只使用一个圆盘。

1. 点到圆心的距离应小于 $1-4/N$。乘以正数 $Nd$ 后两边仍非负，平方保留严格不等式，得到
   $$
   \|Np_i-dc_i\|^2<((N-4)d)^2.
   $$
2. 两个不同圆心的距离应至少为 $2+8/N$。乘以 $N$ 再平方，得到
   $$
   c_i\ne c_j\quad\Longrightarrow\quad
   \|c_i-c_j\|^2\ge(2N+8)^2 .
   $$
3. 每个范数平方都是两个整数平方之和。[Witness.lean](../Inaba13/Witness.lean) 中的 `check` 完全使用整数。反方向依次开方并除以正数，就把两式还原为实数距离。这个等价性由 [IntSpec.lean](../Inaba13/IntSpec.lean) 的 `check_iff` 证明。两个闭单位圆盘若有公共点，圆心距至多为 2，与第二条矛盾。

例如，点为 $(0,0)$ 和 $(2,0)$ 时，如果直接把它们作为圆心，闭盘相切。将圆心改为 $(-4/N,0)$ 与 $(2+4/N,0)$，则点距只有 $4/N$，而圆心间距刚好达到下界 $2+8/N$。把第二个圆心的横坐标减少 $1/N$ 就会被这个较严格的检验拒绝。拒绝只说明当前候选不符合给定间隙要求，不能据此否认点集可覆盖。

随附例子中，按输入顺序从 1 开始计，第 10 和第 11 点都分配到 $(261202889,-262167148)/N$。按同样方式，读者可以从 JSON 逐项恢复所有圆心。

## 搜索、证明与测试各自的职责

- [find_cover.py](find_cover.py) 保留组的绝对位置为有理数，只把组内有界的偏移转成浮点。它尝试共用角度、独立平移和一次修正，也会试验靠近圆周的薄环情形。候选取整在最后进行。它没有实现理想实数抽样，不能将 Lean 的抽样概率保证直接用于该程序。
- 使用的默认搜索上限是 20,000 轮，可以用 `--budget` 调整。搜索上限耗尽只意味着没有找到候选。候选即使来自其他程序，也可以用同一整数条件检验。Python 生成的文件中，输入和圆心均为指定长度的 Lean 向量。
- [Search.lean](../Inaba13/Search.lean) 中的 `Witness.solve` 是另一个有正确性证明的有限搜索。它先检查所给候选，再试直接取整。如果都失败，由第一条不等式可知每个可行圆心的每个坐标离 $\lfloor Np/d\rfloor$ 都不超过 $N$。故每个方向至多有 $2N+1$ 个候选，$n$ 个点共有 $(2N+1)^{2n}$ 种组合。这给出终止证明，但实际使用应提供有效候选。
- [test_example.py](test_example.py) 用 `Fraction` 独立重算几何距离，检查空集、重复、共线、大平移、错误候选和 280 组随机有理点。[Regression.lean](Regression.lean) 检查严格与非严格边界、有效候选、无效候选后直接取整、负数的整除和有限扫描。两者均不把测试样本作为通用证明的前提。

```bash
python3 -B examples/test_example.py
lake build Inaba13.Search
lake env lean examples/Regression.lean
python3 -B examples/test_lean.py
```

最后一条命令在临时目录重新生成并用 Lean 检查六组实例，包含点数与圆心数相同的情形。日志见 [instances.log](../verification/instances.log)。
