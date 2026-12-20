/-
  T0pi_meihua.lean
  梅花易数算法 F16-F22 的纯数学形式化

  工具链: Lean 4.36.0 纯 core (无 Mathlib)

  范围声明 (诚实标注):
  - 本文件只形式化算法的确定性计算结构: 取余函数、值域、互卦/变卦的
    组合性质、两条距离公式的精确有理数求值。不主张任何物理内容。
  - F16-F19 是确定性的整数算法, 形式化后与原始描述逐字对应。
  - F20 按记录的加数求值得 231/25 = 9.24, 与记录的结果 4.24 不一致;
    两者均形式化, 差异如实入档, 不作调和。
  - F21 按记录的算式求值得 17/5 = 3.4, 与记录一致。
  - F22 是单位标尺约定, 形式化为恒等换算。
-/

namespace Meihua

open Rat

/-! ## F16-F18: 起卦取余函数 -/

/-- 非零取余: `n mod k`, 余 0 取 k (梅花易数「余0取8 / 余0取6」惯例)。 -/
def modNZ (n k : Nat) : Nat := let r := n % k; if r = 0 then k else r

theorem modNZ_pos (n k : Nat) (hk : 0 < k) : 0 < modNZ n k := by
  simp only [modNZ]
  split
  · exact hk
  · have h := Nat.mod_lt n hk
    omega

theorem modNZ_le (n k : Nat) (hk : 0 < k) : modNZ n k ≤ k := by
  simp only [modNZ]
  split
  · omega
  · have h := Nat.mod_lt n hk
    omega

/-- F16: 上卦 = (年 + 月 + 日) mod 8, 余 0 取 8。 -/
def shangGua (y m d : Nat) : Nat := modNZ (y + m + d) 8

/-- F17: 下卦 = (年 + 月 + 日 + 时) mod 8, 余 0 取 8 (与 F16 同惯例)。 -/
def xiaGua (y m d t : Nat) : Nat := modNZ (y + m + d + t) 8

/-- F18: 动爻 = (年 + 月 + 日 + 时) mod 6, 余 0 取 6。 -/
def dongYao (y m d t : Nat) : Nat := modNZ (y + m + d + t) 6

theorem shangGua_range (y m d : Nat) :
    1 ≤ shangGua y m d ∧ shangGua y m d ≤ 8 :=
  ⟨modNZ_pos _ _ (by decide), modNZ_le _ _ (by decide)⟩

theorem xiaGua_range (y m d t : Nat) :
    1 ≤ xiaGua y m d t ∧ xiaGua y m d t ≤ 8 :=
  ⟨modNZ_pos _ _ (by decide), modNZ_le _ _ (by decide)⟩

theorem dongYao_range (y m d t : Nat) :
    1 ≤ dongYao y m d t ∧ dongYao y m d t ≤ 6 :=
  ⟨modNZ_pos _ _ (by decide), modNZ_le _ _ (by decide)⟩

/-- 确定性: 同一组输入必得同一组输出 (算法无随机成分)。 -/
theorem triple_det (y m d t y' m' d' t' : Nat)
    (h1 : y = y') (h2 : m = m') (h3 : d = d') (h4 : t = t') :
    shangGua y m d = shangGua y' m' d'
    ∧ xiaGua y m d t = xiaGua y' m' d' t'
    ∧ dongYao y m d t = dongYao y' m' d' t' := by
  subst h1; subst h2; subst h3; subst h4
  exact ⟨rfl, rfl, rfl⟩

/-! ## F19: 互卦与变卦 -/

/-- 卦象: 六爻, 每爻阴/阳 (Bool), 索引 0 为初爻 (第一爻)。 -/
def Hexagram : Type := Fin 6 → Bool

/-- F19a: 互卦 — 下卦取原卦二至四爻, 上卦取原卦三至五爻。 -/
def huGua (h : Hexagram) : Hexagram := fun i =>
  if hi : i.val < 3 then h ⟨i.val + 1, by omega⟩ else h ⟨i.val - 1, by omega⟩

/-- F19b: 变卦 — 动爻所在爻阴阳翻转, 其余爻不变。 -/
def bianGua (h : Hexagram) (k : Fin 6) : Hexagram :=
  fun i => if i = k then !h i else h i

/-- 互卦只依赖原卦第二至五爻 (索引 1 至 4)。 -/
theorem huGua_congr (h1 h2 : Hexagram)
    (hc : ∀ i : Fin 6, 1 ≤ i.val ∧ i.val ≤ 4 → h1 i = h2 i) :
    huGua h1 = huGua h2 := by
  funext i
  unfold huGua
  by_cases hi : i.val < 3
  · simp only [hi]
    exact hc ⟨i.val + 1, by omega⟩ ⟨by simp; try omega, by simp; try omega⟩
  · simp only [hi]
    exact hc ⟨i.val - 1, by omega⟩ ⟨by simp; try omega, by simp; try omega⟩

theorem bianGua_apply_eq (h : Hexagram) (k i : Fin 6) (hik : i = k) :
    bianGua h k i = !h i := by
  simp [bianGua, hik]

theorem bianGua_apply_ne (h : Hexagram) (k i : Fin 6) (hik : i ≠ k) :
    bianGua h k i = h i := by
  simp [bianGua, hik]

/-- 变卦是对合: 翻转两次回到原卦。 -/
theorem bianGua_invol (h : Hexagram) (k : Fin 6) :
    bianGua (bianGua h k) k = h := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [bianGua]
  · simp [bianGua, hik]

/-- 变卦恰改变一爻: 且仅当该爻为动爻时取值不同。 -/
theorem bianGua_changes_iff (h : Hexagram) (k i : Fin 6) :
    bianGua h k i ≠ h i ↔ i = k := by
  by_cases hik : i = k
  · subst hik
    simp only [bianGua]
    cases h i <;> simp
  · simp [bianGua, hik]

/-- 动爻序号 1..6 到爻索引的嵌入 (动爻 n 对应第 n 爻, 索引 n-1)。 -/
def dongIdx (y m d t : Nat) : Fin 6 :=
  ⟨dongYao y m d t - 1, by
    have := (dongYao_range y m d t).2
    omega⟩

/-! ## F20: 距离推演第一条 (记录值与加数之和不一致, 如实入档) -/

/-- F20 按记录的加数求值: 2 + 1 + 3 + 4 - 0.76 = 231/25 = 9.24。 -/
theorem f20_value : ((10 : Int) /. 1) - ((19 : Int) /. 25) = (231 : Int) /. 25 := by
  rw [divInt_sub_divInt _ _ (by decide) (by decide)]
  rw [divInt_eq_divInt_iff (by decide) (by decide)]
  decide

/-- 记录的结果 4.24 = 106/25 与加数求值 231/25 不相等。 -/
theorem f20_archive_mismatch : (231 : Int) /. 25 ≠ (106 : Int) /. 25 := by
  intro h
  have hc := (divInt_eq_divInt_iff (by decide) (by decide)).mp h
  exact absurd hc (by decide)

/-! ## F21: 距离推演第二条 (与记录值一致) -/

/-- F21: ((兑2 + 巽5) × 动爻3) / (乾1 + 坎6) × 1.2 - 0.2 = 17/5 = 3.4 光年。 -/
theorem f21_value :
    (((7 : Int) * 3) /. 7) * ((6 : Int) /. 5) - (1 : Int) /. 5 = (17 : Int) /. 5 := by
  rw [divInt_mul_divInt, divInt_sub_divInt _ _ (by decide) (by decide)]
  rw [divInt_eq_divInt_iff (by decide) (by decide)]
  decide

/-! ## F22: 标尺定义 -/

/-- F22: 标尺约定 1 SL ≡ 1 光年 (换算为恒等)。 -/
def slToLy (n : Rat) : Rat := n

theorem slToLy_id (n : Rat) : slToLy n = n := rfl

end Meihua

/-! ## 公理审计 -/

#print axioms Meihua.modNZ_pos
#print axioms Meihua.modNZ_le
#print axioms Meihua.shangGua_range
#print axioms Meihua.xiaGua_range
#print axioms Meihua.dongYao_range
#print axioms Meihua.triple_det
#print axioms Meihua.huGua_congr
#print axioms Meihua.bianGua_apply_eq
#print axioms Meihua.bianGua_apply_ne
#print axioms Meihua.bianGua_invol
#print axioms Meihua.bianGua_changes_iff
#print axioms Meihua.f20_value
#print axioms Meihua.f20_archive_mismatch
#print axioms Meihua.f21_value
#print axioms Meihua.slToLy_id
