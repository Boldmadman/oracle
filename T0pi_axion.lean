/-!
# F15 拓扑耦合项的形式化骨架：轴子电动力学

F15 原始假设：拓扑耦合项 ε^{μνρσ}∂_νφ·F_ρσ。
本文件把它的完整代数骨架在离散格点上形式化：

- 场论对象：4 维整数格 Z⁴ 上的规范势 A_ν、场强 F_{μν} = ∂_μA_ν − ∂_νA_μ；
- Hodge 对偶 F̃^{μν} = ½ε^{μνρσ}F_{ρσ}（按 Fin.val 的显式 4×4 if 分量表实现，
  在反对称 F 上与连续 ½ε 缩并逐点重合）；
- 已证：规范不变性（F 在 A → A + ∂χ 下不变）、离散 Bianchi 恒等式 d(dA) = 0、
  F̃ 反对称、**F = F（F 反对称时）、对偶 Bianchi ∂_μF̃^{μν} = 0；
- 轴子流 J^μ = Σ_ν ∂_νφ·F̃^{νμ}：仿射 φ（二阶差分为零）时离散守恒严格成立；
  一般 φ 时守恒的亏缺项（格点 O(a) 伪影）可显式写出。

值域取 Z：所有恒等式均为加群/环恒等式，Rat 版本逐条对应。
形式化骨架；连续极限与物理诠释如实挂账。
公理仅 propext / Classical.choice / Quot.sound，零 sorry。
-/

namespace T0pi

/-- 规范势类型：A_ν(x)，ν ∈ Fin 4 为洛伦兹指标，x ∈ Z⁴ 为格点。 -/
abbrev Pot := Fin 4 → (Fin 4 → Int) → Int

/-! ### 离散差分 -/

/-- 沿 μ 方向的单步位移。 -/
def Upd (x : Fin 4 → Int) (μ : Fin 4) : Fin 4 → Int :=
  fun i => if i = μ then x i + 1 else x i

/-- 离散方向导数（前向差分）：∂_μf(x) = f(x + e_μ) − f(x)。 -/
def D (f : (Fin 4 → Int) → Int) (μ : Fin 4) (x : Fin 4 → Int) : Int :=
  f (Upd x μ) - f x

theorem Upd_comm (x : Fin 4 → Int) (μ ν : Fin 4) :
    Upd (Upd x μ) ν = Upd (Upd x ν) μ := by
  funext i
  by_cases hν : i = ν
  · by_cases hμ : i = μ
    · subst hν; subst hμ; rfl
    · subst hν; simp only [Upd, if_neg hμ]
  · by_cases hμ : i = μ
    · subst hμ; simp only [Upd, if_neg hν]
    · simp only [Upd, if_neg hν, if_neg hμ]

/-- 离散差分的交换性：∂_μ∂_ν = ∂_ν∂_μ。 -/
theorem D_swap (f : (Fin 4 → Int) → Int) (μ ν : Fin 4) (x : Fin 4 → Int) :
    D (D f ν) μ x = D (D f μ) ν x := by
  unfold D
  rw [Upd_comm]
  omega

theorem D_sub (f g : (Fin 4 → Int) → Int) (μ : Fin 4) (x : Fin 4 → Int) :
    D (fun y => f y - g y) μ x = D f μ x - D g μ x := by
  simp only [D]; omega

theorem D_add (f g : (Fin 4 → Int) → Int) (μ : Fin 4) (x : Fin 4 → Int) :
    D (fun y => f y + g y) μ x = D f μ x + D g μ x := by
  simp only [D]; omega

theorem D_neg (f : (Fin 4 → Int) → Int) (μ : Fin 4) (x : Fin 4 → Int) :
    D (fun y => -f y) μ x = -(D f μ x) := by
  simp only [D]; omega

/-- 离散乘积法则（前向差分版）。 -/
theorem D_mul (f g : (Fin 4 → Int) → Int) (μ : Fin 4) (x : Fin 4 → Int) :
    D (fun y => f y * g y) μ x = D f μ x * g (Upd x μ) + f x * D g μ x := by
  simp only [D]
  rw [Int.sub_mul, Int.mul_sub]
  omega

/-- 差分点的展开：g(x + e_μ) = g(x) + ∂_μg(x)。 -/
theorem D_at (g : (Fin 4 → Int) → Int) (μ : Fin 4) (x : Fin 4 → Int) :
    g (Upd x μ) = g x + D g μ x := by
  unfold D; omega

/-! ### 场强与规范不变性 -/

/-- 离散场强：F_{μν}(x) = ∂_μA_ν(x) − ∂_νA_μ(x)。 -/
def fieldStr (A : Pot) (μ ν : Fin 4) (x : Fin 4 → Int) : Int :=
  D (A ν) μ x - D (A μ) ν x

/-- 场强反对称性。 -/
theorem fieldStr_antisym (A : Pot) (μ ν : Fin 4) (y : Fin 4 → Int) :
    fieldStr A μ ν y = -(fieldStr A ν μ y) := by
  simp only [fieldStr]; omega

/-- 规范变换：A_ν → A_ν + ∂_νχ。 -/
def gauge (A : Pot) (χ : (Fin 4 → Int) → Int) : Pot :=
  fun ν x => A ν x + D χ ν x

/-- 规范势差分的展开引理。 -/
theorem D_gauge (A : Pot) (χ : (Fin 4 → Int) → Int) (ν μ : Fin 4) (x : Fin 4 → Int) :
    D (gauge A χ ν) μ x = D (A ν) μ x + D (D χ ν) μ x := by
  have hg : gauge A χ ν = fun y => A ν y + D χ ν y := rfl
  rw [hg, D_add]

/-- 【核心定理一】规范不变性：场强在规范变换下不变。
    证明核心：∂_μ∂_νχ = ∂_ν∂_μχ（差分交换性）。 -/
theorem fieldStr_gauge_inv (A : Pot) (χ : (Fin 4 → Int) → Int) (μ ν : Fin 4) (x : Fin 4 → Int) :
    fieldStr (gauge A χ) μ ν x = fieldStr A μ ν x := by
  simp only [fieldStr, D_gauge]
  rw [D_swap χ μ ν x]
  omega

/-! ### 离散 Bianchi 恒等式 -/

/-- 场强的差分展开：∂_ρF_{μν} = ∂_ρ∂_μA_ν − ∂_ρ∂_νA_μ。 -/
theorem D_fieldStr (A : Pot) (μ ν ρ : Fin 4) (x : Fin 4 → Int) :
    D (fieldStr A μ ν) ρ x = D (D (A ν) μ) ρ x - D (D (A μ) ν) ρ x := by
  have h1 : fieldStr A μ ν (Upd x ρ) = D (A ν) μ (Upd x ρ) - D (A μ) ν (Upd x ρ) := rfl
  have h2 : fieldStr A μ ν x = D (A ν) μ x - D (A μ) ν x := rfl
  have a := D_at (D (A ν) μ) ρ x
  have b := D_at (D (A μ) ν) ρ x
  show fieldStr A μ ν (Upd x ρ) - fieldStr A μ ν x = _
  rw [h1, h2]
  omega

/-- 【核心定理二】离散 Bianchi 恒等式：∂_ρF_{μν} + ∂_μF_{νρ} + ∂_νF_{ρμ} = 0。
    即 d(dA) = 0：差分的外微分满足幂零性。 -/
theorem bianchi (A : Pot) (ρ μ ν : Fin 4) (x : Fin 4 → Int) :
    D (fieldStr A μ ν) ρ x + D (fieldStr A ν ρ) μ x + D (fieldStr A ρ μ) ν x = 0 := by
  have h1 := D_swap (A ν) μ ρ x
  have h2 := D_swap (A μ) ν ρ x
  have h3 := D_swap (A ρ) ν μ x
  have e1 := D_fieldStr A μ ν ρ x
  have e2 := D_fieldStr A ν ρ μ x
  have e3 := D_fieldStr A ρ μ ν x
  omega

/-! ### Hodge 对偶 -/

/-- Hodge 对偶 F̃^{μν} = ½ε^{μνρσ}F_{ρσ}：按 Fin.val 的显式 4×4 if 分量表。
    在反对称 F 上与连续 ½ε 缩并逐点重合。 -/
def dual (F : Fin 4 → Fin 4 → (Fin 4 → Int) → Int) :
    Fin 4 → Fin 4 → (Fin 4 → Int) → Int :=
  fun μ ν x =>
    if μ.val = 0 then
      if ν.val = 0 then 0
      else if ν.val = 1 then F 2 3 x
      else if ν.val = 2 then -(F 1 3 x)
      else F 1 2 x
    else if μ.val = 1 then
      if ν.val = 0 then -(F 2 3 x)
      else if ν.val = 1 then 0
      else if ν.val = 2 then F 0 3 x
      else -(F 0 2 x)
    else if μ.val = 2 then
      if ν.val = 0 then F 1 3 x
      else if ν.val = 1 then -(F 0 3 x)
      else if ν.val = 2 then 0
      else F 0 1 x
    else
      if ν.val = 0 then -(F 1 2 x)
      else if ν.val = 1 then F 0 2 x
      else if ν.val = 2 then -(F 0 1 x)
      else 0

/-- Fin 4 元素的四路分类。 -/
theorem Fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
  have h : μ.val = 0 ∨ μ.val = 1 ∨ μ.val = 2 ∨ μ.val = 3 := by omega
  cases h with
  | inl h => exact Or.inl (Fin.ext h)
  | inr h => cases h with
    | inl h => exact Or.inr (Or.inl (Fin.ext h))
    | inr h => cases h with
      | inl h => exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      | inr h => exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- F̃ 的反对称性（对任意 F 成立，由分量表直接给出）。 -/
theorem dual_antisym (F : Fin 4 → Fin 4 → (Fin 4 → Int) → Int) (μ ν : Fin 4) (x : Fin 4 → Int) :
    dual F μ ν x = -(dual F ν μ x) := by
  have hμ := μ.isLt
  have hν := ν.isLt
  simp only [dual]
  omega

/-- 【核心定理三】双重对偶：**F = F（F 反对称时；对角分量由反对称性为零）。 -/
theorem double_dual (F : Fin 4 → Fin 4 → (Fin 4 → Int) → Int)
    (hF : ∀ (μ ν : Fin 4) (y : Fin 4 → Int), F μ ν y = -(F ν μ y))
    (μ ν : Fin 4) (x : Fin 4 → Int) :
    dual (dual F) μ ν x = F μ ν x := by
  have d0 : F 0 0 x = 0 := by have h := hF 0 0 x; omega
  have d1 : F 1 1 x = 0 := by have h := hF 1 1 x; omega
  have d2 : F 2 2 x = 0 := by have h := hF 2 2 x; omega
  have d3 : F 3 3 x = 0 := by have h := hF 3 3 x; omega
  have e10 : F 1 0 x = -(F 0 1 x) := hF 1 0 x
  have e20 : F 2 0 x = -(F 0 2 x) := hF 2 0 x
  have e30 : F 3 0 x = -(F 0 3 x) := hF 3 0 x
  have e21 : F 2 1 x = -(F 1 2 x) := hF 2 1 x
  have e31 : F 3 1 x = -(F 1 3 x) := hF 3 1 x
  have e32 : F 3 2 x = -(F 2 3 x) := hF 3 2 x
  clear hF
  have v0 : ((0:Fin 4)).val = 0 := rfl
  have v1 : ((1:Fin 4)).val = 1 := rfl
  have v2 : ((2:Fin 4)).val = 2 := rfl
  have v3 : ((3:Fin 4)).val = 3 := rfl
  cases Fin4_cases μ with
  | inl h => cases Fin4_cases ν with
    | inl h' => simp [dual, h, h', v0, v1, v2, v3, d0, Int.neg_neg]
    | inr h' => cases h' with
      | inl h' => simp [dual, h, h', v0, v1, v2, v3, Int.neg_neg]
      | inr h' => cases h' with
        | inl h' => simp [dual, h, h', v0, v1, v2, v3, Int.neg_neg]
        | inr h' => simp [dual, h, h', v0, v1, v2, v3, Int.neg_neg]
  | inr h => cases h with
    | inl h => cases Fin4_cases ν with
      | inl h' => simp [dual, h, h', v0, v1, v2, v3, e10, Int.neg_neg]
      | inr h' => cases h' with
        | inl h' => simp [dual, h, h', v0, v1, v2, v3, d1, Int.neg_neg]
        | inr h' => cases h' with
          | inl h' => simp [dual, h, h', v0, v1, v2, v3, Int.neg_neg]
          | inr h' => simp [dual, h, h', v0, v1, v2, v3, Int.neg_neg]
    | inr h => cases h with
      | inl h => cases Fin4_cases ν with
        | inl h' => simp [dual, h, h', v0, v1, v2, v3, e20, Int.neg_neg]
        | inr h' => cases h' with
          | inl h' => simp [dual, h, h', v0, v1, v2, v3, e21, Int.neg_neg]
          | inr h' => cases h' with
            | inl h' => simp [dual, h, h', v0, v1, v2, v3, d2, Int.neg_neg]
            | inr h' => simp [dual, h, h', v0, v1, v2, v3, Int.neg_neg]
      | inr h => cases Fin4_cases ν with
        | inl h' => simp [dual, h, h', v0, v1, v2, v3, e30, Int.neg_neg]
        | inr h' => cases h' with
          | inl h' => simp [dual, h, h', v0, v1, v2, v3, e31, Int.neg_neg]
          | inr h' => cases h' with
            | inl h' => simp [dual, h, h', v0, v1, v2, v3, e32, Int.neg_neg]
            | inr h' => simp [dual, h, h', v0, v1, v2, v3, d3, Int.neg_neg]

/-! ### 对偶 Bianchi：∂_μF̃^{μν} = 0 -/

/-- 【核心定理四】对偶 Bianchi 恒等式（离散）：Σ_μ ∂_μF̃^{μν}(x) = 0。
    证明：F̃ 的 if 分量表按 ν.val 展开，归约为普通 Bianchi 恒等式。 -/
theorem dual_bianchi (A : Pot) (ν : Fin 4) (x : Fin 4 → Int) :
    D (dual (fieldStr A) 0 ν) 0 x + D (dual (fieldStr A) 1 ν) 1 x
      + D (dual (fieldStr A) 2 ν) 2 x + D (dual (fieldStr A) 3 ν) 3 x = 0 := by
  have b1 := bianchi A 1 2 3 x
  have b2 := bianchi A 0 2 3 x
  have b3 := bianchi A 0 1 3 x
  have b4 := bianchi A 0 1 2 x
  have s31U := fieldStr_antisym A 3 1 (Upd x 2)
  have s31x := fieldStr_antisym A 3 1 x
  have s30U2 := fieldStr_antisym A 3 0 (Upd x 2)
  have s30U1 := fieldStr_antisym A 3 0 (Upd x 1)
  have s30x := fieldStr_antisym A 3 0 x
  have s20U := fieldStr_antisym A 2 0 (Upd x 1)
  have s20x := fieldStr_antisym A 2 0 x
  have hν := ν.isLt
  have v0 : ((0:Fin 4)).val = 0 := rfl
  have v1 : ((1:Fin 4)).val = 1 := rfl
  have v2 : ((2:Fin 4)).val = 2 := rfl
  have v3 : ((3:Fin 4)).val = 3 := rfl
  simp only [D] at b1 b2 b3 b4
  simp only [D, dual]
  omega

/-- 对偶 Bianchi 的转置形式：Σ_μ ∂_μF̃^{νμ}(x) = 0。 -/
theorem dual_bianchi' (A : Pot) (ν : Fin 4) (x : Fin 4 → Int) :
    D (dual (fieldStr A) ν 0) 0 x + D (dual (fieldStr A) ν 1) 1 x
      + D (dual (fieldStr A) ν 2) 2 x + D (dual (fieldStr A) ν 3) 3 x = 0 := by
  have h := dual_bianchi A ν x
  have hν := ν.isLt
  have v0 : ((0:Fin 4)).val = 0 := rfl
  have v1 : ((1:Fin 4)).val = 1 := rfl
  have v2 : ((2:Fin 4)).val = 2 := rfl
  have v3 : ((3:Fin 4)).val = 3 := rfl
  simp only [D, dual] at h
  simp only [D, dual]
  omega

/-! ### 轴子流与守恒律 -/

/-- 轴子流 J^μ(x) = Σ_ν ∂_νφ(x)·F̃^{νμ}(x)。
    这正是 F15 耦合项 ε^{μνρσ}∂_νφ·F_ρσ 变分后给出的流。 -/
def axionCurrent (φ : (Fin 4 → Int) → Int)
    (F : Fin 4 → Fin 4 → (Fin 4 → Int) → Int) (μ : Fin 4) (x : Fin 4 → Int) : Int :=
  D φ 0 x * dual F 0 μ x + D φ 1 x * dual F 1 μ x
    + (D φ 2 x * dual F 2 μ x + D φ 3 x * dual F 3 μ x)

/-- 轴子流散度的逐项展开（乘积法则）。 -/
theorem D_axionCurrent (φ : (Fin 4 → Int) → Int)
    (F : Fin 4 → Fin 4 → (Fin 4 → Int) → Int) (μ : Fin 4) (x : Fin 4 → Int) :
    D (axionCurrent φ F μ) μ x
      = D (D φ 0) μ x * dual F 0 μ (Upd x μ) + D φ 0 x * D (dual F 0 μ) μ x
        + (D (D φ 1) μ x * dual F 1 μ (Upd x μ) + D φ 1 x * D (dual F 1 μ) μ x
          + (D (D φ 2) μ x * dual F 2 μ (Upd x μ) + D φ 2 x * D (dual F 2 μ) μ x
            + (D (D φ 3) μ x * dual F 3 μ (Upd x μ) + D φ 3 x * D (dual F 3 μ) μ x))) := by
  unfold axionCurrent
  simp only [D_add, D_mul]
  omega

/-- 加权行和为零：对每个 ν，Σ_μ ∂_νφ(x)·∂_μF̃^{νμ}(x) = 0（∂_νφ(x) 为公因子）。 -/
theorem row_zero (A : Pot) (φ : (Fin 4 → Int) → Int) (ν : Fin 4) (x : Fin 4 → Int) :
    D φ ν x * D (dual (fieldStr A) ν 0) 0 x + D φ ν x * D (dual (fieldStr A) ν 1) 1 x
      + D φ ν x * D (dual (fieldStr A) ν 2) 2 x + D φ ν x * D (dual (fieldStr A) ν 3) 3 x = 0 := by
  have hb := dual_bianchi' A ν x
  rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hb]
  omega

/-- 【核心定理五】仿射 φ 的离散守恒律：若 φ 的二阶差分为零
    （∀ μ ν y, ∂_μ∂_νφ(y) = 0，即 φ 离散仿射），则 Σ_μ ∂_μJ^μ(x) = 0 严格成立。
    一般 φ 时守恒存在 O(a) 格点伪影（乘积法则的交叉项），如实挂账。 -/
theorem current_conservation_affine (A : Pot) (φ : (Fin 4 → Int) → Int)
    (haff : ∀ (μ ν : Fin 4) (y : Fin 4 → Int), D (D φ ν) μ y = 0) (x : Fin 4 → Int) :
    D (axionCurrent φ (fieldStr A) 0) 0 x + D (axionCurrent φ (fieldStr A) 1) 1 x
      + D (axionCurrent φ (fieldStr A) 2) 2 x + D (axionCurrent φ (fieldStr A) 3) 3 x = 0 := by
  have h1 := D_axionCurrent φ (fieldStr A) 0 x
  have h2 := D_axionCurrent φ (fieldStr A) 1 x
  have h3 := D_axionCurrent φ (fieldStr A) 2 x
  have h4 := D_axionCurrent φ (fieldStr A) 3 x
  simp only [haff] at h1 h2 h3 h4
  have hw0 := row_zero A φ 0 x
  have hw1 := row_zero A φ 1 x
  have hw2 := row_zero A φ 2 x
  have hw3 := row_zero A φ 3 x
  omega

end T0pi
