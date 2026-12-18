# 从积分不等式到内核重放

先看 [主定理](Inaba13.lean) 和 [数学说明](PROOF.md)，再检查 [Ledger.lean](Inaba13/Ledger.lean) 的 `Fast.all_radii`。以下说明这个连续半径上界从哪里来、哪些计算进入了证明、工程验证具体检查哪些内容。

## 1. 把不连续的分数换成适用于一个小块的上界

写 $H(x,v)$ 为扣去公共项后的修正分数。它可能取 $-1,0,12$。若知道真实位移 $v$ 距一个代表点 $c$ 不超过 $\delta$，则格距函数的 1-Lipschitz 性质给出
$$
 |g(x+v)-g(x+c)|\le\delta,\qquad
 |g(e+v)-g(e+c)|\le\delta .
$$
第二式中的 $e$ 是从最近格点出发的单位投影。这里始终保留第一点及它的最近格点，所以投影方向没有被近似。

- 在可能得 12 分的部分，把第二点的比较放宽到 $g(x+c)\le g(x)+\delta$，把阻挡条件放宽到 $g(e+c)+\delta\ge1$。这些都是原条件的必要条件，因此不会漏算正分。
- 在可能扣一分的部分，仅在 $g(x+c)>g(x)+\delta$ 时扣分。此时第二点确实更远，不会多扣。

由此得到一个对整个小块成立的上包络 $H_\delta(x,c)$。令 $E(c,\delta)$ 为它在基本域上的平均。此后可以用一份对 $E$ 的上界同时处理许多真实位移，**无需假设分数对位移连续**。相关定义见 [Envelope.lean](Inaba13/Envelope.lean) 和 [Mesh.lean](Inaba13/Mesh.lean)。

## 2. 靠近零的距离单独处理

[Reduced.lean](Inaba13/Reduced.lean) 的 `small_radius` 合并下列三段。三段均达到第一个非临界目标 $0.01345$。

| 距离 | 理由 | 入口 |
| --- | --- | --- |
| $0<r\le1/8192$ | 正分区域落在窄条带中。平方距离之差为仿射函数，沿至少一个格基的斜率有下界，故条带面积可控 | [TinyGeometry.lean](Inaba13/TinyGeometry.lean) |
| $1/8192\le r\le1/128$ | 把相反的方向配对，使用六边形顶点附近一定出现的负分抵消正分 | [Paired.lean](Inaba13/Paired.lean)、[ShortRings.lean](Inaba13/ShortRings.lean) |
| $1/128\le r\le1/16$ | 旋转反射后用两个实参数表示位移，验证 240 个矩形和 29,188 个一维子区间 | [ConeData.lean](Inaba13/ConeData.lean)、[ConeResult.lean](Inaba13/ConeResult.lean) |

以第三段为例，`Cone.Verified` 的两个切分构造子让左右子证明共用同一个端点。根节点覆盖整个参数矩形。每个叶子给出六份分段证书，其检查由 `decide +kernel` 完成。`Cone.Verified.sound` 证明通过检查的矩形上处处满足积分界。这一步不依赖数值程序对分割无缝性的报告。

## 3. 较大半径怎样覆盖整个连续区域

[Schedule.lean](Inaba13/Schedule.lean) 把 $[1/16,48]$ 分成 48 段。每段的主要参数为 $L,p,n,s,K,d$，步长 $s$ 为奇数。对于 $0\le i<n$，第 $i$ 个圆环覆盖
$$
 \frac{p+is}{L}\le r\le \frac{p+(i+1)s}{L},\qquad
 q=p+is+(s-1)/2.
$$
中点半径为 $(q+1/2)/L$。整周分为 $24K$ 个等角小格，角中点为 $(2k+1)\pi/(24K)$。利用三角格每 $60^\circ$ 的旋转对称及镜像反射，只需取 $0\le k<2K$。

令 $Q=p+ns$，$v_0$ 为上述极坐标中点。把 $\|v-v_0\|^2$ 展开，角度部分使用 $2(1-\cos u)\le u^2$。半径偏差至多 $s/(2L)$，角偏差至多 $\pi/(24K)\le17/(128K)$，两个半径都不超过 $Q/L$。于是
$$
 \|v-v_0\|^2\le\left(\frac{s}{2L}\right)^2+\left(\frac{17Q}{128KL}\right)^2.
$$
所以只要核对 $(64sK)^2+(17Q)^2\le(dK)^2$，就得到 $\|v-v_0\|\le d/(128L)$。

中点还要移到可共用的细格代表点 $c$。令 $\Phi(a,b)=(2a+b,\sqrt3 b)$。用正弦、余弦的泰勒界和有向取整得到 32 位方向数 $u,v'$，使 $u/2^{32}$、$v'/2^{32}$ 与单位方向的两个格基坐标各相差至多 $10^{-9}$。因此
$$
 x=(2q+1)u/2^{33},\qquad y=(2q+1)v'/2^{33}
$$
与 $Lv_0$ 的格基坐标分别相差至多 $0.0001$，这里使用了调度中的 $q<100000$。方向数本身也由整数程序检查。

利用正六边形的三组平行边，令
$$
 A=\lfloor2x+y\rfloor,\quad B=\lfloor x+2y\rfloor,\quad C=\lfloor x-y\rfloor,
 \quad i'=\left\lfloor\frac{A+C+2}{3}\right\rfloor,\quad
 j'=\left\lfloor\frac{B+1-C}{3}\right\rfloor .
$$
因为 $A-B-C$ 只可能为 0 或 1，按余数分类，三个线性式 $2i'+j',i'+2j',i'-j'$ 各自落在 $[A,A+1],[B,B+1],[C,C+1]$。再加上方向误差，三个线性式的误差都至多为 $1.0003$。它们的共同约束为正六边形，外接圆半径至多 $2(1.0003)/\sqrt3\le148/128$。故把 $v_0$ 取到 $c=\Phi(i'/L,j'/L)$ 时产生的距离误差至多 $148/(128L)$。用三角不等式，两次误差合为
$$
 \delta=\frac{d+148}{128L}.
$$
这个常数利用了六边形几何。旧的逐坐标舍入界为 $223/(128L)$，以上改进使同一个容许误差可以覆盖更大的圆环。

主要实现见 [StrideGeometry.lean](Inaba13/StrideGeometry.lean)、[RaySound.lean](Inaba13/RaySound.lean)、[HexRound.lean](Inaba13/HexRound.lean)、[HexError.lean](Inaba13/HexError.lean) 和 [Addr.lean](Inaba13/Addr.lean)。

## 4. 一份代表点证书为什么足够

将 $H_\delta$ 加 1 变为非负函数。对第一点按最近格点平移到中心六边形，再分成六个三角形。有多个最近格点时可以把相关三角形的非负贡献都算入，所以仍是上界。旋转每个三角形使外法线朝右，写
$$
 z=sF(t),\qquad F(t)=(1,t/\sqrt3),\quad 0\le s\le1,\quad -1\le t\le1.
$$
面积元为 $(s/\sqrt3)\,ds\,dt$，除以基本域面积 $2\sqrt3$，得到
$$
 E(c,\delta)+1\le\frac16\sum_{j=1}^6\int_{-1}^1 J_j(t)\,dt,\qquad
 J_j(t)=\int_0^1 s[1+H_\delta(sF(t),c_j)]\,ds .
$$
这里 $c_j$ 同步旋转。令 $u=s^2$，则 $s\,ds=du/2$，而 $\|sF(t)\|^2=u/G(t)$，其中 $G(t)=3/(3+t^2)$。能得正分的部分只在 $G(t)\le u\le U(t)$，$U=\min(1,TG)$，$T=79/75$。忽略负分先得 $J_j\le1/2+6(U-G)$。

**缩小可能的正分区间。** 对格点 $k$，写 $w=k-c_j$ 和 $L_w(t)=2F(t)\cdot w$。第二点相对 $k$ 的平方距离与第一点平方距离之差是
$$
 \|sF(t)-w\|^2-\|sF(t)\|^2=\|w\|^2-sL_w(t).
$$
右边对 $t$ 是仿射的。若某个格点在一小段上始终满足 $\sqrt G L_w\ge\|w\|^2+2\delta$，则投影点到它的平方距离至多 $1-2\delta<(1-\delta)^2$，因而阻挡不可能发生。

另一类证书提供仿射函数 $M(t)\ge1$。若对每个候选格点，都能保证 $L_w\le-4\delta$，或保证 $D_w=\|w\|^2-(12/5)\delta\ge0$ 且 $L_w\le MD_w$，那么在 $G<u\le R=M^{-2}$ 时上述平方差至少为 $2.4\delta$。原因是第一种情况下 $s>0.6$，第二种情况下 $sM\le1$。由于 $2\|sF(t)\|+\delta\le4/\sqrt3+1/20<2.4$，第二点的格距严格超过第一点格距加 $\delta$。这消去一部分正分，还能在远区确定负分。检查有限个候选就够了，候选窗口外的格点由 [Exclusion.lean](Inaba13/Exclusion.lean) 中的几何估计统一排除。

**把剩余积分转成有理不等式。** 若 $R\le TG$，可用 $J_j\le1/2+6(U-R)$。若 $R\ge TG$，则 $U=TG\le R$，在 $U<u\le R$ 上可扣分，得到 $J_j\le1/2+(U-R)/2$。判断不了时退回保守界。对一段 $[a,b]$，仿射函数 $M$ 两端值若为 $m,n$，就有 $\int_a^b M(t)^{-2}\,dt=(b-a)/(mn)$。直接对 $(t-a)/(mM(t))$ 求导即可验证。

为估计 $\int_a^b G(t)\,dt$，作代换 $z=(t-a)/(3+at)$，于是 $G(t)\,dt=3\,dz/(1+3z^2)$。从 $0$ 到 $z_b=(b-a)/(3+ab)$ 积分，用下式夹住结果。
$$
 \frac{3z_b}{1+z_b^2}\ \le\ \int_a^b G(t)\,dt\
 \le\ \frac{3z_b(5+4z_b^2)}{5+9z_b^2}.
$$
左、右两个有理函数在 $z=0$ 都为零。将它们的导数分别减去 $3/(1+3z^2)$，约分后分子为 $-12z^4$ 和 $324z^6$，分母为正。这给出上述两个方向的界。因端点为有理数，积分的可靠上下界现在都可由整数乘法与有向取整验证。

具体见 [Slices.lean](Inaba13/Slices.lean)、[RadialIntegral.lean](Inaba13/RadialIntegral.lean)、[Guard.lean](Inaba13/Guard.lean)、[Pade.lean](Inaba13/Pade.lean)、[Pricing.lean](Inaba13/Pricing.lean) 与 [PaidCell.lean](Inaba13/PaidCell.lean)。

## 5. 证书怎样成为 Lean 证明

[Binary.lean](Inaba13/Binary.lean)、[Rows.lean](Inaba13/Rows.lean)、[RayBits.lean](Inaba13/RayBits.lean) 和 [MassTree.lean](Inaba13/MassTree.lean) 中的检查函数只需要 Lean 自带的自然数、位运算、递归和布尔运算。每个检查都有实数意义的正确性证明。外部程序可以提供任意位串，只有满足所需结论的检查结果才能用于主定理。

1. **积分权值。** 将每一段的横截面端点 $t$ 编为 $2621440(1+t)$。每个扇区先读长度，再依次读右端点与估计方法，要求从最左端连续走到最右端。计算失败时使用保守的大值。令 $S_0=10^7$，`Fast.pay_sound` 证明 $1+E(c,\delta)\le\mathrm{pay}/S_0$。一条非空表项给出的整数权值 $w$ 还需满足 $\mathrm{pay}\le w$。
2. **缺失项。** 表中存储的是 $16777215-w$ 的 24 位字段。空项、未命中的索引或分支外的查询退到 $w=16777215$。[TableSound.lean](Inaba13/TableSound.lean) 的 `limit_ok` 给出这个默认值的几何上界。`Certified.good` 证明整个查找函数对每一个允许的索引都安全。因而遗漏一个位置不会自动算成零代价。
3. **方向。** `checkRays` 逐项验证两个打包的方向向量。通过的结果经 [RaySound.lean](Inaba13/RaySound.lean) 转换成第 3 节需要的实数误差界。方向编号来自实际的求和下标。
4. **圆环。** 由 $E\le w/S_0-1$，若目标是 $m/S_0$，则只要检验
   $$
   \sum_{k=0}^{2K-1} w_k\le2K(S_0+m).
   $$
   三种目标分子分别为 $134500,193300,173700$。`MassTree.append` 在类型中写明右段的起点必须是左段起点加上步长乘以左段长度。相同的权值函数、方向、步长和上界被固定在整棵树的类型中。
5. **覆盖连续区间。** `Fast.Prepared.sums` 将整数和转成积分不等式。`Fast.connected` 检查实际调度中相邻区间的端点、目标与几何参数，`Fast.close` 接受全部 48 段的证明。最后 [Ledger.lean](Inaba13/Ledger.lean) 给每段传入对应的数值证明，得 `Fast.all_radii : Wide.Estimate`。

`decide +kernel` 直接让 Lean 的内核归约闭布尔表达式。用来找分割、择取积分估计或编排任务的 C++ 和 Python 代码不在主定理的证明项中。工程没有将外部程序的退出状态、浮点计算结果或哈希值当作数学定理。

### 规模和可定位性

| 网格分母 $L$ | 分段 | 圆环 | 代表点 | 角度求和项 |
| ---: | ---: | ---: | ---: | ---: |
| 1,216 | 18 | 4,864 | 123,830 | 5,762,156 |
| 2,560 | 2 | 19 | 15,536 | 39,270 |
| 34,200 | 1 | 10 | 23,972 | 24,020 |
| 832 | 9 | 2,344 | 58,102 | 3,791,964 |
| 912 | 18 | 6,479 | 69,769 | 16,454,302 |
| **合计** | **48** | **13,716** | **291,209** | **26,071,712** |

[Checks](Inaba13/Checks/) 下的 329 个模块由 60 个权值分片、5 个权值汇总、48 个方向模块、168 个角度和分片及 48 个角度和汇总组成。`W02s004` 表示第 2 号权值表的第 4 号分片，`M20` 表示第 20 号调度任务的汇总，编号从零开始。`R1201` 记录 $K=1201$ 所需的方向。

原表一个参数为 $(p,Q)$ 的区间有 $Q-p$ 个圆环，每个整周有 $24Q$ 个方向。按十二重对称约化后还需 $2Q(Q-p)$ 项。仅最后五行合计就有 $18\,558\,443\,520$ 项。新方案对第 3 节的每段计 $n(2K)$ 项。由 `Stride.old_size` 和 `Fast.counts`，[Audit.lean](Audit.lean) 验证旧数量大于新数量的 711 倍、小于 712 倍。这个比较只涉及角度求和项数，两套方法的网格和目标上界都不同，不能将比值直接解释为运行时间之比。

## 6. 验证步骤与信任边界

### 先做一个小检查

```bash
lean --version
lean Mini.lean
bash fetch.sh
bash quick.sh
```

[Mini.lean](Mini.lean) 是从主工程抽出的纯整数演示。它没有第三方导入。[QuickCheck.lean](QuickCheck.lean) 还证明真实积分界 $C(r)\le0.01345$ 对整个 $[1/16,77/1216]$ 成立。这个圆环取 $L=1216,p=76,s=1,K=54,d=100$，所以包络容差为 $248/(128L)$。其中代表点 $(22,22)$ 的整数代价为 $10007543$，故 $E\le10007543/10^7-1=0.0007543$。三个破坏性测试分别少报一单位代价、改动一个方向位和将圆环总和上限置零，检查器对三个输入均返回 `false`。这些只是回归测试，通用的可靠性来自证明。

### 在导入工程之前写定命题

执行 `bash audit/target.sh`。脚本把本工程的编译目录从搜索路径移除，在新目录里单独编译 [Target.lean](audit/Target.lean)。该文件只导入 Mathlib，定义十三点原命题、带统一间隙的命题和至多十三点的集合命题。接着 [Bind.lean](audit/Bind.lean) 同时导入这三个命题与证明。四个赋值的右端分别只写一个完整定理名，不提供任何额外参数。Lean 必须确认左边已写定的命题与证明类型相符。

对照实验在同一个复平面类型上进行。将目标定为 `∀ p : Fin 13 → ℂ, Inaba13.DiskCover13 p`，用 `fail_if_success exact @Inaba13.thirteen_of_table` 要求旧定理直接赋值时失败，再用 `exact @Inaba13.thirteen` 关闭目标。两者打印出的公理相同，差别在于前者还要一个 `TableBounds` 参数。见[命题检查记录](verification/target.log)。

### 全工程

```bash
LEAN_NUM_THREADS=1 bash verify.sh
```

[verify.sh](verify.sh) 按下列顺序运行，任一步失败都会退出。所有步骤均可单独运行。

| 步骤 | 主要检查 |
| --- | --- |
| `lake build` | 从实际导入关系构建到根模块 `Inaba13`。Lake 保留成功分片，意外中断后可以再次运行 |
| `lake env lean Audit.lean` | 用仅含 Mathlib 概念的两个独立类型直接接收主定理。检查 18 个结论的公理依赖，若有白名单外的项立即报错 |
| `lake env lean -s65536 Dependencies.lean` | 沿基础工程七个结论的证明项追到 `Wide.count`、`Wide.cost_total`、`Fine.base` 和 `Fast.all_radii`，再追到全部 329 个数值模块。检查这些推导没有引用旧表格前提，并核对其中六条确实使用了双点同时落入空隙的下界与截断估计 |
| `lean Mini.lean`、`lake env lean QuickCheck.lean` | 小规模整数证明、真实圆环与错误输入 |
| `lake env lean examples/Regression.lean`、`lake env lean examples/Instance.lean` | 整数边界、有限搜索小测试和独立的十三点实例 |
| `lake env lean -s65536 --run Replay.lean` | 在新的外部依赖环境内重新送检每个项目声明，包括数值分片与根模块 |

标准公理允许名单是 `propext`、`Classical.choice`、`Quot.sound`。仅看 `#print axioms` 还不足以排除未证的输入条件，因为一个以 `TableBounds` 为前提的蕴含式同样可以只有这三项。因此还检查**类型**，并通过 [Dependencies.lean](Dependencies.lean) 检查证明项中实际使用的常量。

[Replay.lean](Replay.lean) 第一次加载模块只为读取声明及证明项。其后另建一个仅导入外部库的环境，确认那里既没有项目模块，也没有待查结论。它拒绝本工程中的新增公理、不安全或部分定义、直接的占位证明以及同名冲突。不同模块可能产生完全一样的等式定理，只有声明一致时才去重。每个模块的声明由 `Lean.Environment.replay` 按依赖次序交给内核。最后逐项检查列出的 43 个关键声明确实出现在新环境中。

这种重放仍使用同一版本 Lean 的内核与工程锁定的第三方库。它不重新证明 Mathlib 本身，也不代表有另一套定理证明器独立翻译了整个证明。

### 分段重放与中断恢复

首次重放从只有外部依赖的环境开始。运行环境在第 241 个模块通过后中断，已经完成的类型、公理、依赖审计和当时的进度都在[初次日志](verification/lean.log)。为了避免依赖一次不中断的长进程，补充了与 [Replay.lean](Replay.lean) 使用同一内核接口的[分段版本](audit/Segment.lean)。[完整分段日志](verification/replay.log) 重新覆盖 1 至 451 的所有模块，包括中断之前已经检查过的部分。

分段为何可以合并，需要核对三个事实。

1. **次序固定。** [Order.lean](audit/Order.lean) 从根模块的实际依赖次序列出[模块清单](verification/order.txt)。四列依次是编号、模块名、声明条目数和按名称去重后的新增数。基础工程有 451 个模块，共 72,010 个条目。三个同名等式定理由不同模块重复产生，只有类型和证明一致才允许合并，最后共有 72,007 个不同声明。
2. **前提受限。** 区间 $(a,b]$ 表示核验第 $a+1$ 至第 $b$ 个模块。第一段的起点为零。后续段在外部库之外仅导入清单中的前 $a$ 个项目模块，要求名称、顺序完全一致，并逐项比较已有声明和原始输入中的声明。比较包括定理的类型和证明项。当前段的新声明逐一交给 `Lean.Environment.replay`。验证单独的后缀只能说明在前缀成立时后缀通过，所以各段要覆盖从第一个模块到根模块的完整序列。
3. **输入不变且没有遗漏。** [运行脚本](audit/replay.py) 在每段前后比较输入文件哈希，只在 Lean 正常退出且记录与清单相符时保存一个完成标记。恢复时重新检查输入清单和已完成段的本地记录。核验结束后对每个模块比对编号、名字和新增声明数，逐一核对 43 个应当出现在最终环境中的关键结论。这样，前一段的结论正好能供后面的段使用。

依赖安装完成后可直接运行下面的命令。脚本会先调用 Lake 构建基础工程。

```bash
LEAN_NUM_THREADS=1 python3 -B audit/replay.py
```

首次运行创建新的工作目录，终端会输出 `Working directory`。若中断，用 `--resume` 指定自己先前生成的目录。默认每段 18 个模块，`--width` 可调整段长。指定非零 `--after` 或小于 451 的 `--until` 只做局部检查。请勿把别人提供的工作目录当作已核验的检查点。分发包不包含检查点、缓存或外部编译结果。

以下两个命令只核对随附日志的结构和完整性，并用改坏的样本测试检查器，不能代替内核重放。见[清单匹配与测试结果](verification/inventory.log)。

```bash
python3 -B audit/replay.py --inspect verification/replay.log
python3 -B audit/test_replay.py
```

### 多点修正的附加检查

[更强的概率推导](HIGHER.md) 有四个独立的附加模块，入口为 [Inaba13/Many/Main.lean](Inaba13/Many/Main.lean)。运行 `bash higher.sh`。脚本先用 Lake 构建这些模块，然后在新的临时目录只链接已构建的基础模块，把项目原有的二进制目录从模块搜索路径中移去，按导入顺序重新编译四个源码文件。

[audit/Many.lean](audit/Many.lean) 用只含 Mathlib 名称的类型直接核对带间隙的十三点定理，并检查九个加强结论的公理和证明依赖。它要求证明中确实出现四档联合概率、逐样本扣分、加强的行计数和连续半径估计，并排除直接调用已完成的原平面定理、旧表格假设及单对截断期望定理。

[audit/ReplayMany.lean](audit/ReplayMany.lean) 以基础工程为前提，检查新环境还没有任何附加模块，再重放四个模块的声明。这与基础的 [Replay.lean](Replay.lean) 合起来覆盖两条证明。复核基础工程时无需额外构建加强证明，反之，复核加强证明要有已构建的基础模块。见[加强版日志](verification/higher.log)。

### 从空的项目缓存再建一次

```bash
LEAN_NUM_THREADS=2 bash clean.sh
```

[clean.sh](clean.sh) 在临时目录只复制 Lean 源文件、工具链版本和 Lake 的配置及清单。临时工程开始时没有 `.lake/build`，只共享外部依赖缓存 `.lake/packages`。脚本先后校验源文件哈希，再做构建、类型与公理审计、依赖和回归检查。它不重复耗时的内核重放。临时工程会在结束时清理。

### 独立的整数交叉检查

运行 `python3 -B certificates/crosscheck.py` 即可从分发的 `.lean` 文本中读出调度、权值和方向数。这个脚本只需要 Python 标准库，不调用 C++ 生成器，也不导入 Lean。它重新计算泰勒递推、取整、几何误差条件和 13,716 个圆环的角度和，检查用到的所有地址与给出的非空表项恰好相等。它把积分权值当作输入，不能替代 Lean 对单个权值、压缩树结构和积分不等式的证明。

[交叉检查日志](verification/crosscheck.log) 中，`max-ceil` 是每段里最坏的 $\lceil\sum w_k/(2K)\rceil-10^7$。最紧的段是任务 20，$q=68401$，向上取整后 $193214<193300$。最后一列是相应未除以 $2K$ 的整数和余量。生成器的日志记录加安全余量前的候选值，而 [emit.py](certificates/fast/emit.py) 在每个权值上再加 20 个单位。因此这两份日志的数值相差 20 是预期行为。Lean 使用较大的值。

### 可选的证书再生成

需要 GNU C++17、OpenMP、GMP 及其 C++ 接口、Python 3 和 Bash。两条脚本均在新建的临时目录中运行，比较成功后不覆盖分发源码。

```bash
bash certificates/cone.sh
bash certificates/fast/regenerate.sh
python3 examples/mini.py
python3 -B examples/test_example.py
```

外部生成器可用浮点选择候选，故不同平台产生的候选存在差异的可能。即使另一台机器给出了不同的分割，随附的 Lean 证书仍由 Lean 单独检查。再生成用于可复现性对照，并非数学证明的前提。

### 日志索引

- [复核摘要](verification/SUMMARY.md) 与 [单独编译命题后的类型检查](verification/target.log)
- [两次基础构建的逐字节比较](verification/compare.log) 与 [模块及声明计数](verification/inventory.log)
- [首次构建、公理、依赖和中断前的重放](verification/lean.log)
- [覆盖全部基础模块的分段重放](verification/replay.log) 与 [附加模块重放](verification/higher.log)
- [无本工程缓存的独立构建](verification/clean.log)
- [单文件演示](verification/mini.log) 与 [首个真实圆环](verification/quick.log)
- [小半径再生成](verification/cone.log) 与 [全部大半径分片再生成](verification/regenerate.log)
- [示例程序和边界测试](verification/examples.log)

Lean 4.24.0 由 [lean-toolchain](lean-toolchain) 指定。Mathlib 的提交为 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。采用 [lake-manifest.json](lake-manifest.json) 中的版本，避免更新依赖后改变计算行为。程序使用较大的 Lean 任务栈，设置见 [lakefile.toml](lakefile.toml)。内存紧张时可将 `LEAN_NUM_THREADS` 设为 1，并分开运行重放与从源码重建。
