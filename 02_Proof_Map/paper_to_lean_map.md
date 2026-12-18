# 论文与 Lean 证明对照

适用 [署名稿](../01_Paper/main.pdf)，41 页（目录 p.2）。页码按本轮编译的 PDF 与 LaTeX 标签核对。[原始声明表](Paper_Lean.tsv) 保留 R76 旧标签，查新位置以本表为准。[文献版本表](Sources159.tsv) 列原始 PDF 的 SHA-256。路径以交付根目录为基准。

## 一、五个直接结论

|页码与命题|Jellium.R160 下的声明|显式输入|结论与对应证据|入口|
|---|---|---|---|---|
|p.4 定理 1 第一个不等式|physical_exact160|G|−1448053927419448491963052/10²⁴ ≤ e_Jel132，A、K|L、P|
|p.4 定理 1 十二位界|physical_decimal160|G|−1448053927420/10¹² ≤ e_Jel132，A、K|L、P|
|p.4 定理 2 严格分离，p.32 §8|strict_separation160|G、S|对每个 f，−J(f) < e_Jel132，A、K|L、P、D|
|p.4 定理 2 定量分离，p.32 §8|quantitative_separation160|G、S|对每个 f，−J(f)+37872460/10¹² ≤ e_Jel132，A、K|L、P、D|
|p.4 定理 2 地板，p.34 命题 B.1|all_screen_floor160|仅 S|1448091799880/10¹² ≤ J(f)，A、K|L、D|

- **Lean 内核已证**。L 指本机实际执行的 [cold_all.py](../03_Lean_Supplement/evidence18b/cold_all.py) 全冷构建和 [verify_logs.py](../03_Lean_Supplement/cold160/verify_logs.py) 日志核验。见 [现场记录](../03_Lean_Supplement/evidence18b/)、[回执](../03_Lean_Supplement/receipt.json) 和 [封箱说明](../03_Lean_Supplement/README.md)。两次退出码均为 0。reproduce.sh 为事后整理的便捷包装，论文记录为语法检查。公开版另已通过预检，装配差异见封箱说明。五根精确源码见下。A 为 [c0511](../03_Lean_Supplement/c0511.log)，逐根仅 propext、Classical.choice、Quot.sound。K 为 [c0512](../03_Lean_Supplement/c0512.log)，46 个负签名及 33 条必经路径。A、K 从历史日志中原样摘出，见上述链接。并非每个中间定义都有单独的负控。
- **外部引用定理与图形输入**。G 是以下四个显式参数。S 是所给 f 的 Screen143 条件。两类条件均出现在类型中，不是另加的内核公理。actual_floor158 经 all_screen_floor159 传到 all_screen_floor160，只取 S，路径另含 actual_dual158、weak_dual_all144 与 actual_score150。把两个十进制数相减的 separation_gap143 单独不足以证明逐 f 分离。
- **Python 独立验算**。在 04_Exact_Python_Checks 下统一使用 `python -I -S -B`，P 为 [verify_all.py 日志](../05_Review_Logs/verify_all.py.log)，D 为 [separation/checks_separation.py 日志](../05_Review_Logs/checks_separation.py.log)。另见 [portable/run_portable.py 日志](../05_Review_Logs/run_portable.py.log) 的七项物理负控，D 含八个变异和提高一个末位单位的拒绝。Python 核对有限算术，解析含义由证明给出。
- **仅诊断**。与 BCC 的距离、经验改善比率不进入五根。pp.28–31 §7 有各自适用范围的成本不等式，不能充当命题 B.1 或普遍物理结论。pp.32–34 附录 A 列活跃几何表。

## 二、定义、推理依赖与外部前提

1. p.3 §2 及 pp.4–9 式 (1)–(4)。cube125 是闭立方体，side132 取实立方根，List.range N 恰有 N 个不同标签。E_N132 对标签上单射的全空间赋值取 sInf。球外或立方体外点仍可竞争。E127 对有向和除二，背景密度一。e_Jel132 先取实值商再嵌入 EReal 并取 atTop 下极限。零项不影响尾滤子。
2. pp.9–13 (S1)–(S3)、pp.13–21 (G1)、pp.21–27 (5)–(8)。全局 .68 不足以进入缩放价格。深七 >.683，降至 .68286 后仍过缩放门槛。式 (8) 的具体常数及论文成本区间下端没有作为物理根的输出。Python 核成本 30 位工作界包住 36 位复算，先加有理账单，减三项精确抵扣，最后成本向上舍入。参见 [反例](../05_Review_Logs/rounding.py)。
3. pp.3–4、34–36 (9)–(13)。Screen143 要求实连续径向，任意有限列表、任意实权重半正定，q 可积且逐点在零外非负。v143 在零处使用全定义逆元，单点不影响积分。没有要求 f 可积或频谱有密度。J143 的半因子乘原点值与积分之和。
4. pp.14–15 §5.1、pp.36–40 附录 C。以下页码为 arXiv 指定版本的印刷页。两个最优性与两个几何输入要在同一对构型的各自最小夹角上配对使用。

|G|原文出处|精确范围及转接|
|---|---|---|
|p13 / PaperMax159|[1002.1439v3](https://arxiv.org/pdf/1002.1439v3#page=3) p.3 图 1、定理 1|13 个互异单位向量，在所有同规模单位点集上最大化最小夹角。paper_optimal159 → Optimal142 13。|
|p14 / PaperMax159|[1410.2536v2](https://arxiv.org/pdf/1410.2536v2#page=3) p.3 图 1 右图、定理 1|14 点同样量词。paper_optimal159 → Optimal142 14。|
|s13 / Source13_159|1002.1439v3 p.3 图 1 后 Remark，p.6 命题 3.8 前 ρ 关系|u₂=π/2，u₅=ρ(u₂)，u₉=2π−2u₅，u₁₃=ρ(u₉)，α+2u₁₃+π/2=2π。map13_159 → Contact13_142。|
|s14 / MT14_159|1410.2536v2 p.3 图 1 右图及定理 1，p.4 §2.1，p.6 命题 3.2(1–5)|依图读取下面的 16 个面及循环顺序。扇区角 α≤u<π，每顶点和 2π，三角形等角，四边形对角相等、邻角半角余切积为 cos δ。map14_159 → FaceData142。|

这里按文献图形给出角数据的存在性。图到有序面的对应是外部输入。接入以后由 mapped_inputs159 合并，代数根与界不依赖印刷近似值。

### 式 (8) 与内核证明的衔接（pp.27、39）

封箱 archives 内 Task132 的 ledger132/Instance132.lean 中，finite_lower132 用 finite_min132 与 finite_close_ledger132 取得对每个 N≥1 的 E_N132 ≥ −N C_hi132 − K_tot132 L²。ThermoCore132.lean 中 thermo_transfer132 通过 surface_zero132 令 K_tot132/L 趋于零。thermo_lower132 再用 C_hi_interval132 的上端。后续实例化接入 thermo_lower_actual141，经过 R142 的球面码推导以及 R159 的外部输入映射，最终得到 physical_exact160。

- K_tot132 = K0_131 + H125(7)(α+ε) + H125(13)D_ann，其中 H125(d)=1458(d+2)。K0_131 采用 Bp131=2916 与自身壳层上界。这与正文的表面积误差同阶，不要求两套常数相等。正文 K₁<0.009 只作量级说明。
- BillDefs132.lean 中 C0_hi132 取 24 位核成本上端加精确账单。C_hi132 再减 cov108、ann106 与 ShortWitness.lo/scale。这个构造足够推出相同的最终上端。第 8 页的较紧中间区间仍需正文的高精度计算。舍入反例仅针对用较粗的上端重现该中间区间。
- p.7 的变号论证由正文核成本界与 p.34 命题 B.1 推出。它是两条结论的解析推论，不另计为顶层声明。

### 冷链审计与证据范围

原始 ZIP SHA-256 为 1f381433b8acb86aee98c8cd08a14831ded0bd9fe9ed1413cd30296c353ca129。修订 ZIP 为 e0920cb84e8996d0430664dad7fae9a2ab67bb7e362a009a53bcf8810bdf12ae。513 项检查、46 项负签名均对应修订后的独立冷重建。receipt.json 的 stages 提供分阶段参数，evidence18b/ 保存时间、输出、错误流和退出码，没有顶层 shell 命令逐字记录。


- p.39 附录 C。原驱动 ZIP 1f381433… 的 c0449 把打印子集误作完整公理表。修订 ZIP e0920cb8… 只调整 cold_checks.py 与 SHA256SUMS，见 [gate.diff](../03_Lean_Supplement/gate.diff)。Lean 源码未变。R164 复查 R160 记录的一致性与顶层日志是否齐备，[attestation.diff](../03_Lean_Supplement/attestation.diff) 仅调整旁证工具中的包与输入清单摘要。Lean、Mathlib 固定 v4.16.0，其余公开依赖见 [packages.tsv](../03_Lean_Supplement/public-kit/packages.tsv)。
- p.37。按 faces14_159 的 16 个循环读取 28 条边，每条恰出现两次。14 个顶点各有四个扇区，邻接环均闭合。扇区角取自定理 1 的最优嵌入，角和由命题 3.2(3) 给出，不能仅用组合计数推出。对应 S 的一个实例是连续延拓的 erf(r)/r。
- pp.37–38 分节表区分内核证明、独立算术和解析叙述，并附顶层 Lean 定义与正文公式对照简表。§§2–6 和附录 A 的活动价格接入 thermo_lower_actual141。§7 不进入该根。附录 B 的屏蔽界独立成立。Lean 紧凑求积见 Compact151.lean 中 compactPanel151，80 个面板各宽 1/2，节点间隔 1/64。Python 使用 1280 个面板各宽 1/32，实域 10370 叶。两者证明同一命题 B.1。

## 三、封箱声明原文


### cold160/Instance160.lean

```lean
import Instance159

/- R160 freezes, rather than strengthens, the five paper-facing claims.
The two maxima are hypotheses. At exactly their respective attained minima
we require the 13-point incidence and existence of the 14-point sectors.
The universal screening floor requires none of these four hypotheses. -/
namespace Jellium.R160
open Jellium.R86 Jellium.R132 Jellium.R143 Jellium.R159
noncomputable section
set_option maxHeartbeats 1500000

theorem physical_exact160
    {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}
    (p13 : PaperMax159 (by decide : 2 ≤ 13) u13)
    (p14 : PaperMax159 (by decide : 2 ≤ 14) u14)
    (s13 : Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13))
    (s14 : MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14)) :
    ((-1448053927419448491963052 / 10^24 : ℝ) : EReal) ≤ e_Jel132 :=
  physical_exact159 p13 p14 s13 s14

theorem physical_decimal160
    {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}
    (p13 : PaperMax159 (by decide : 2 ≤ 13) u13)
    (p14 : PaperMax159 (by decide : 2 ≤ 14) u14)
    (s13 : Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13))
    (s14 : MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14)) :
    ((-1448053927420 / 10^12 : ℝ) : EReal) ≤ e_Jel132 :=
  physical_decimal159 p13 p14 s13 s14

theorem strict_separation160
    {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}
    (p13 : PaperMax159 (by decide : 2 ≤ 13) u13)
    (p14 : PaperMax159 (by decide : 2 ≤ 14) u14)
    (s13 : Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13))
    (s14 : MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14))
    {f : Space86 → ℝ} (hf : Screen143 f) :
    ((-J143 f : ℝ) : EReal) < e_Jel132 :=
  strict_separation159 p13 p14 s13 s14 hf

theorem quantitative_separation160
    {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}
    (p13 : PaperMax159 (by decide : 2 ≤ 13) u13)
    (p14 : PaperMax159 (by decide : 2 ≤ 14) u14)
    (s13 : Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13))
    (s14 : MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14))
    {f : Space86 → ℝ} (hf : Screen143 f) :
    ((-J143 f + 37872460 / 10^12 : ℝ) : EReal) ≤ e_Jel132 :=
  quantitative_separation159 p13 p14 s13 s14 hf

theorem all_screen_floor160 {f : Space86 → ℝ} (hf : Screen143 f) :
    (1448091799880 : ℝ) / 10^12 ≤ J143 f :=
  all_screen_floor159 hf

end
end Jellium.R160

```

### cube125/Common125.lean

```lean
def cube125 (L : ℝ) : Set Space86 := {x | ∀ a : Fin 3, 0 ≤ x a ∧ x a ≤ L}
```

### field127/Common127.lean

```lean
def E127 (Ω : Set Space86) (A : List ℕ) (c : ℕ → Space86) : ℝ :=
  U121 Ω A c + bgSelf127 Ω
```

### ledger132/ThermoCore132.lean

```lean
def side132 (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 3 : ℝ)

def E_N132 (N : ℕ) : ℝ := sInf { e | ∃ d : ℕ → Space86,
    Set.InjOn d {i | i ∈ List.range N} ∧ e = E127 (cube125 (side132 N)) (List.range N) d }

def e_Jel132 : EReal := liminf (fun N : ℕ => ((E_N132 N / (N : ℝ) : ℝ) : EReal)) atTop
```

### dual143/DualDefs143.lean

```lean
def Radial143 (f : Space86 → ℝ) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → f x = f y

def PositiveType143 (f : Space86 → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Space86) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * f (x i - x j)

def v143 (x : Space86) : ℝ := ‖x‖⁻¹

def q143 (f : Space86 → ℝ) (x : Space86) : ℝ := v143 x - f x

structure Screen143 (f : Space86 → ℝ) : Prop where
  continuous : Continuous f
  radial : Radial143 f
  positiveType : PositiveType143 f
  residualInt : Integrable (q143 f)
  residualNonneg : ∀ x ≠ 0, 0 ≤ q143 f x

def J143 (f : Space86 → ℝ) : ℝ := (f 0 + ∫ x, q143 f x) / 2
```

### mapping159/Map13.lean

```lean
def rho13_159 (u d : ℝ) : ℝ :=
  2 * (π/2 - arctan (tan (u/2) * cos d))

def Source13_159 (d : ℝ) : Prop :=
  let u5 := rho13_159 (π/2) d
  let u9 := 2*π - 2*u5
  let u13 := rho13_159 u9 d
  arccos (cos d / (1 + cos d)) + 2*u13 + π/2 = 2*π
```

### mapping159/Map14.lean

```lean
def faces14_159 : List (List V14_159) :=
  [[L,B,R,T], [L,T,P], [T,A,P], [T,R,E,A], [R,F,E], [R,B,D,F], [B,Q,D], [L,Q,B], [L,P,X,Q], [P,A,U,X], [X,V,D,Q], [X,U,V], [A,E,Y,U], [U,Y,V], [V,Y,F,D], [E,F,Y]]

def triAngle14_159 (δ : ℝ) := arccos (cos δ / (1 + cos δ))

def MT14_159 (δ : ℝ) : Prop :=
  ∃ u : List V14_159 → V14_159 → ℝ,
    (∀ f ∈ faces14_159, ∀ x ∈ f, triAngle14_159 δ ≤ u f x ∧ u f x < π) ∧
    (∀ x, ((faces14_159.filter (fun f => decide (x ∈ f))).map (fun f => u f x)).sum = 2 * π) ∧
    (∀ f ∈ faces14_159, f.length = 3 → ∀ x ∈ f, u f x = triAngle14_159 δ) ∧
    (∀ i j k l, [i,j,k,l] ∈ faces14_159 →
      let f := [i,j,k,l]
      u f i = u f k ∧ u f j = u f l ∧
      (tan (u f i / 2))⁻¹ * (tan (u f j / 2))⁻¹ = cos δ)
```

### mapping159/PaperOptimal159.lean

```lean
def anglePairs159 (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => ij.1 ≠ ij.2)

def pairAngle159 {n : ℕ} (u : Fin n → Space86) (ij : Fin n × Fin n) : ℝ :=
  Real.arccos ⟪u ij.1, u ij.2⟫_ℝ

def paperAngle159 {n : ℕ} (h : 2 ≤ n) (u : Fin n → Space86) : ℝ :=
  (anglePairs159 n).inf' (anglePairs_nonempty159 h) (pairAngle159 u)

structure PaperMax159 {n : ℕ} (h : 2 ≤ n) (u : Fin n → Space86) : Prop where
  inj : Function.Injective u
  unit : ∀ i, ‖u i‖ = 1
  maximal : ∀ v : Fin n → Space86, Function.Injective v → (∀ i, ‖v i‖ = 1) →
    paperAngle159 h v ≤ paperAngle159 h u
```

## 四、R159 的 26 条逐项索引

每项列新页码与引用、类型、前提及依赖。L 运行全链，A、K 按第一节审计依赖该行的根。定义行仅展开定义。R159 独立命令与原标签见同目录原表。


### ENERGY · p.3 §2 定义

```lean
Jellium.R132.e_Jel132 : EReal
```

前提　none

依赖　ThermoCore132: liminf over all positive integer volumes; E_N132 noncolliding all-space infimum; density 1, 1/r

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### EXT.O13 · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R142.Optimal142 : ℝ → Prop
```

前提　Optimal142 13 δ13

依赖　ExtremalBridge142: TammesUpper141 + attained unit-vector code; input, not proved here

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### EXT.O14 · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R142.Optimal142 : ℝ → Prop
```

前提　Optimal142 14 δ14

依赖　ExtremalBridge142: TammesUpper141 + attained unit-vector code; input, not proved here

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### EXT.C13 · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R142.Contact13_142 : ℝ → Prop
```

前提　Contact13_142 (Real.cos δ13)

依赖　Thirteen142: existential u5,u9,u13; two angle sums & two tangent products; see map13_159

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### EXT.F14 · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R142.FaceData142 : ℝ → (ℝ → ℝ) → ℝ → ℝ → Prop
```

前提　FaceData142 (Real.arccos (Real.cos δ14 / (1 + Real.cos δ14))) (rho142 (Real.cos δ14)) a b

依赖　Faces142: L sum plus FaceArm142 for each of a,b; see map14_159

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### SCREEN · pp.3–4 §2 定义

```lean
Jellium.R143.Screen143 : (Space86 → ℝ) → Prop
```

前提　class definition only

依赖　DualDefs143: real, continuous, radial, all finite PSD, integrable q=v−f, q≥0 off 0; not all screening methods

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### COST · p.3 §2 定义

```lean
Jellium.R143.J143 : (Space86 → ℝ) → ℝ
```

前提　none

依赖　DualDefs143: half of f(0) + integral of q (whole sum halved)

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### WITNESS · p.4 定理 2，p.32 命题 B.1

```lean
Jellium.R158.actual_dual158 : Dual143 actualWitness143
```

前提　none

依赖　Instance158: real_nonneg158 supplies former hs of actual_dual_gap_extended157; no free witness positivity

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### FLOOR · p.4 定理 2，p.32 命题 B.1

```lean
Jellium.R158.actual_floor158 : ∀ {f : Space86 → ℝ}, Screen143 f → (1448091799880 : ℝ)/10^12 ≤ J143 f
```

前提　only Screen143 f

依赖　Instance158 → floor_of_dual158 + actual_dual158; actual_score150 + weak_dual_all144. Pointwise for every f, not a physical bound

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### GAP.ARITH · p.4 定理 2，p.31 §8

```lean
Jellium.R143.separation_gap143 : (1448091799880 : ℝ)/10^12 - (1448053927420 : ℝ)/10^12 = 37872460/10^12
```

前提　none

依赖　Instance143: rational subtraction only; no use of conditional actual_floor143

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### PHYS24 · p.4 定理 1，p.26 (8)

```lean
Jellium.R142.thermo_lower_contact_exact142 : ∀ {δ13 δ14 a b : ℝ}, Optimal142 13 δ13 → Optimal142 14 δ14 → Contact13_142 (Real.cos δ13) → FaceData142 (Real.arccos (Real.cos δ14 / (1 + Real.cos δ14))) (rho142 (Real.cos δ14)) a b → ((-1448053927419448491963052 / 10^24 : ℝ) : EReal) ≤ e_Jel132
```

前提　EXT.O13 + EXT.O14 + EXT.C13 + EXT.F14; same δ13,δ14

依赖　Instance142 → contact_remark13_142 + thermo_lower_tammes_exact142 → sph13_from_remark142 + sph14_from_faces142 → thermo_lower_actual141. Liminf endpoint, not equality with cost

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### PHYS12 · p.4 定理 1，p.26 (8)

```lean
Jellium.R142.thermo_lower_contact_decimal142 : ∀ {δ13 δ14 a b : ℝ}, Optimal142 13 δ13 → Optimal142 14 δ14 → Contact13_142 (Real.cos δ13) → FaceData142 (Real.arccos (Real.cos δ14 / (1 + Real.cos δ14))) (rho142 (Real.cos δ14)) a b → ((-1448053927420 / 10^12 : ℝ) : EReal) ≤ e_Jel132
```

前提　EXT.O13 + EXT.O14 + EXT.C13 + EXT.F14; same δ13,δ14

依赖　Instance142 → contact_remark13_142 + thermo_lower_tammes_decimal142 → sph13_from_remark142 + sph14_from_faces142 → thermo_lower_decimal141. Liminf endpoint, not equality with cost

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### STRICT · p.4 定理 2，p.31 §8

```lean
Jellium.R158.separation_strict158 : ∀ {δ13 δ14 a b : ℝ}, Optimal142 13 δ13 → Optimal142 14 δ14 → Contact13_142 (Real.cos δ13) → FaceData142 (Real.arccos (Real.cos δ14 / (1 + Real.cos δ14))) (rho142 (Real.cos δ14)) a b → ∀ {f : Space86 → ℝ}, Screen143 f → ((-J143 f : ℝ) : EReal) < e_Jel132
```

前提　EXT.O13 + EXT.O14 + EXT.C13 + EXT.F14; same δ13,δ14; Screen143 f

依赖　Instance158 → strict_of_dual158 → gap_of_dual158, actual_dual158; pointwise strict separation

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### GAP · p.4 定理 2，p.31 §8

```lean
Jellium.R158.separation_gap158 : ∀ {δ13 δ14 a b : ℝ}, Optimal142 13 δ13 → Optimal142 14 δ14 → Contact13_142 (Real.cos δ13) → FaceData142 (Real.arccos (Real.cos δ14 / (1 + Real.cos δ14))) (rho142 (Real.cos δ14)) a b → ∀ {f : Space86 → ℝ}, Screen143 f → ((-J143 f + 37872460/10^12 : ℝ) : EReal) ≤ e_Jel132
```

前提　EXT.O13 + EXT.O14 + EXT.C13 + EXT.F14; same δ13,δ14; Screen143 f

依赖　Instance158 → gap_of_dual158 → thermo_lower_contact_decimal142 + floor_of_dual158 with actual_dual158; uniform pointwise margin, no infimum attainment required

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### SRC.MAX · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R159.PaperMax159 : ∀ {n : ℕ}, 2 ≤ n → (Fin n → Space86) → Prop
```

前提　PaperMax159 (by decide : 2 ≤ 13) u13; PaperMax159 (by decide : 2 ≤ 14) u14

依赖　PaperOptimal159: injective unit optimizer maximizing the off-diagonal minimum, external

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### SRC.13 · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R159.Source13_159 : ℝ → Prop
```

前提　Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13)

依赖　Map13: incidence at the very same angle using ρ links in radians, external

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### SRC.14 · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R159.MT14_159 : ℝ → Prop
```

前提　MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14)

依赖　Map14: existence of sectors on ordered faces, stars, angle ranges & rhombus rules, external; no geometric realization asserted

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.MAX · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R159.paper_optimal159 : ∀ {n : ℕ} {h : 2 ≤ n} {u : Fin n → Space86}, PaperMax159 h u → Optimal142 n (paperAngle159 h u)
```

前提　SRC.MAX

依赖　PaperOptimal159: finite minimum attained, universally bounded by maximality

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.13 · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R159.map13_159 : ∀ {δ : ℝ}, Optimal142 13 δ → Source13_159 δ → Contact13_142 (Real.cos δ)
```

前提　EXT.O13 + SRC.13 at δ

依赖　Map13: selected arccot branch, angle and product identities

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.14 · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R159.map14_159 : ∀ {δ : ℝ}, Optimal142 14 δ → MT14_159 δ → ∃ a b : ℝ, FaceData142 (Real.arccos (Real.cos δ / (1 + Real.cos δ))) (rho142 (Real.cos δ)) a b
```

前提　EXT.O14 + SRC.14 at δ

依赖　Map14: extract L and both arms from sector data

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.INPUTS · pp.13–15 §5.1，pp.35–38 附录 C

```lean
Jellium.R159.mapped_inputs159 : ∀ {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}, PaperMax159 (by decide : 2 ≤ 13) u13 → PaperMax159 (by decide : 2 ≤ 14) u14 → Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13) → MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14) → (let δ13 := paperAngle159 (by decide : 2 ≤ 13) u13; let δ14 := paperAngle159 (by decide : 2 ≤ 14) u14; ∃ a b : ℝ, Optimal142 13 δ13 ∧ Optimal142 14 δ14 ∧ Contact13_142 (Real.cos δ13) ∧ FaceData142 (Real.arccos (Real.cos δ14 / (1 + Real.cos δ14))) (rho142 (Real.cos δ14)) a b)
```

前提　SRC.MAX for n=13 and 14 + SRC.13 + SRC.14, each at its optimizer minimum

依赖　Instance159: MAP.MAX + MAP.13 + MAP.14

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.PHYS24 · p.4 定理 1，p.26 (8)

```lean
Jellium.R159.physical_exact159 : ∀ {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}, PaperMax159 (by decide : 2 ≤ 13) u13 → PaperMax159 (by decide : 2 ≤ 14) u14 → Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13) → MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14) → ((-1448053927419448491963052 / 10^24 : ℝ) : EReal) ≤ e_Jel132
```

前提　SRC.MAX for n=13 and 14 + SRC.13 + SRC.14, each at its optimizer minimum

依赖　Instance159 via MAP.INPUTS → PHYS24

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.PHYS12 · p.4 定理 1，p.26 (8)

```lean
Jellium.R159.physical_decimal159 : ∀ {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}, PaperMax159 (by decide : 2 ≤ 13) u13 → PaperMax159 (by decide : 2 ≤ 14) u14 → Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13) → MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14) → ((-1448053927420 / 10^12 : ℝ) : EReal) ≤ e_Jel132
```

前提　SRC.MAX for n=13 and 14 + SRC.13 + SRC.14, each at its optimizer minimum

依赖　Instance159 via MAP.INPUTS → PHYS12

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.STRICT · p.4 定理 2，p.31 §8

```lean
Jellium.R159.strict_separation159 : ∀ {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}, PaperMax159 (by decide : 2 ≤ 13) u13 → PaperMax159 (by decide : 2 ≤ 14) u14 → Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13) → MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14) → ∀ {f : Space86 → ℝ}, Screen143 f → ((-J143 f : ℝ) : EReal) < e_Jel132
```

前提　SRC.MAX for n=13 and 14 + SRC.13 + SRC.14, each at its optimizer minimum; Screen143 f

依赖　Instance159 via MAP.INPUTS → STRICT

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.GAP · p.4 定理 2，p.31 §8

```lean
Jellium.R159.quantitative_separation159 : ∀ {u13 : Fin 13 → Space86} {u14 : Fin 14 → Space86}, PaperMax159 (by decide : 2 ≤ 13) u13 → PaperMax159 (by decide : 2 ≤ 14) u14 → Source13_159 (paperAngle159 (by decide : 2 ≤ 13) u13) → MT14_159 (paperAngle159 (by decide : 2 ≤ 14) u14) → ∀ {f : Space86 → ℝ}, Screen143 f → ((-J143 f + 37872460/10^12 : ℝ) : EReal) ≤ e_Jel132
```

前提　SRC.MAX for n=13 and 14 + SRC.13 + SRC.14, each at its optimizer minimum; Screen143 f

依赖　Instance159 via MAP.INPUTS → GAP

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

### MAP.FLOOR · p.4 定理 2，p.32 命题 B.1

```lean
Jellium.R159.all_screen_floor159 : ∀ {f : Space86 → ℝ}, Screen143 f → (1448091799880 : ℝ)/10^12 ≤ J143 f
```

前提　only Screen143 f

依赖　Instance159 → FLOOR (no optimizer or contact assumptions)

公理清单　propext, Classical.choice, Quot.sound。审计 A、K，入口 L。

## 五、K 记录的传递依赖

```
R160_CONTRACT_PATH Jellium.R160.physical_exact160 -> Jellium.R159.physical_exact159
R160_CONTRACT_PATH Jellium.R160.physical_exact160 -> Jellium.R159.mapped_inputs159
R160_CONTRACT_PATH Jellium.R160.physical_exact160 -> Jellium.R159.paper_optimal159
R160_CONTRACT_PATH Jellium.R160.physical_exact160 -> Jellium.R159.map13_159
R160_CONTRACT_PATH Jellium.R160.physical_exact160 -> Jellium.R159.map14_159
R160_CONTRACT_PATH Jellium.R160.physical_exact160 -> Jellium.R142.thermo_lower_contact_exact142
R160_CONTRACT_PATH Jellium.R160.physical_decimal160 -> Jellium.R159.physical_decimal159
R160_CONTRACT_PATH Jellium.R160.physical_decimal160 -> Jellium.R159.mapped_inputs159
R160_CONTRACT_PATH Jellium.R160.physical_decimal160 -> Jellium.R159.paper_optimal159
R160_CONTRACT_PATH Jellium.R160.physical_decimal160 -> Jellium.R159.map13_159
R160_CONTRACT_PATH Jellium.R160.physical_decimal160 -> Jellium.R159.map14_159
R160_CONTRACT_PATH Jellium.R160.physical_decimal160 -> Jellium.R142.thermo_lower_contact_decimal142
R160_CONTRACT_PATH Jellium.R160.strict_separation160 -> Jellium.R159.strict_separation159
R160_CONTRACT_PATH Jellium.R160.strict_separation160 -> Jellium.R159.mapped_inputs159
R160_CONTRACT_PATH Jellium.R160.strict_separation160 -> Jellium.R159.paper_optimal159
R160_CONTRACT_PATH Jellium.R160.strict_separation160 -> Jellium.R159.map13_159
R160_CONTRACT_PATH Jellium.R160.strict_separation160 -> Jellium.R159.map14_159
R160_CONTRACT_PATH Jellium.R160.strict_separation160 -> Jellium.R142.thermo_lower_contact_decimal142
R160_CONTRACT_PATH Jellium.R160.strict_separation160 -> Jellium.R158.actual_dual158
R160_CONTRACT_PATH Jellium.R160.strict_separation160 -> Jellium.R158.separation_strict158
R160_CONTRACT_PATH Jellium.R160.quantitative_separation160 -> Jellium.R159.quantitative_separation159
R160_CONTRACT_PATH Jellium.R160.quantitative_separation160 -> Jellium.R159.mapped_inputs159
R160_CONTRACT_PATH Jellium.R160.quantitative_separation160 -> Jellium.R159.paper_optimal159
R160_CONTRACT_PATH Jellium.R160.quantitative_separation160 -> Jellium.R159.map13_159
R160_CONTRACT_PATH Jellium.R160.quantitative_separation160 -> Jellium.R159.map14_159
R160_CONTRACT_PATH Jellium.R160.quantitative_separation160 -> Jellium.R142.thermo_lower_contact_decimal142
R160_CONTRACT_PATH Jellium.R160.quantitative_separation160 -> Jellium.R158.actual_dual158
R160_CONTRACT_PATH Jellium.R160.quantitative_separation160 -> Jellium.R158.separation_gap158
R160_CONTRACT_PATH Jellium.R160.all_screen_floor160 -> Jellium.R159.all_screen_floor159
R160_CONTRACT_PATH Jellium.R160.all_screen_floor160 -> Jellium.R158.actual_dual158
R160_CONTRACT_PATH Jellium.R160.all_screen_floor160 -> Jellium.R158.actual_floor158
R160_CONTRACT_PATH Jellium.R160.all_screen_floor160 -> Jellium.R144.weak_dual_all144
R160_CONTRACT_PATH Jellium.R160.all_screen_floor160 -> Jellium.R150.actual_score150
R160_CONTRACT_PASS 46 negative signatures
```
