module

public import LagrangeAcademy.PartI.Ch08Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 第13章 多期間の有限市場とマーチンゲール

第8章の有限の確率 `FinProb` の上で、時間とともに増える情報と、マーチンゲールを扱う。

- 条件付き期待値：観測 `obs : Ω → β` の値が同じ状態を 1 つのブロックとみなし、ブロックの中で確率の
  重みをつけて平均する（`condExp`）。確率が正なら、ブロックの重み `mass` も正になる。
- 塔の性質：細かい観測で平均してから粗い観測で平均しても、粗い観測で直接平均しても同じ
  （`condExp_condExp`）。観測を 1 つのブロックにすると、期待値の期待値（`expect_condExp`）になる。
- 情報の流れ `InfoFlow`：時点ごとの観測の列。後の時点の観測から、前の時点の観測が分かる。
- マーチンゲール `IsMartingale`：適合していて、次の時点の条件付き期待値が今の値に等しい。
  期待値は時間によらない（`IsMartingale.expect_eq`）。

Mathlib の `condExp` との一致は示さない。
-/

@[expose] public section

namespace LagrangeAcademy.Ch13

open LagrangeAcademy.Ch08

/-! ## 有限の条件付き期待値 -/

section CondExp

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β] (P : FinProb Ω) (obs : Ω → β)

/-- 観測値が `b` のブロックの確率の合計。 -/
noncomputable def mass (b : β) : ℝ := ∑ ω, if obs ω = b then P.prob ω else 0

/-- 観測値が `b` のブロックでの、`P.prob ω * X ω` の合計。 -/
noncomputable def num (X : Ω → ℝ) (b : β) : ℝ :=
  ∑ ω, if obs ω = b then P.prob ω * X ω else 0

/-- 条件付き期待値：状態 `ω` と観測値が同じ状態のブロックで、`X` を確率の重みで平均した値。 -/
noncomputable def condExp (X : Ω → ℝ) (ω : Ω) : ℝ := num P obs X (obs ω) / mass P obs (obs ω)

/-- どの状態の確率も正なら、ブロックの確率の合計も正である。 -/
theorem mass_pos (hP : ∀ ω, 0 < P.prob ω) (ω : Ω) : 0 < mass P obs (obs ω) := by
  unfold mass
  apply Finset.sum_pos'
  · intro i _
    split_ifs
    · exact (hP i).le
    · exact le_rfl
  · exact ⟨ω, Finset.mem_univ _, by simp [hP ω]⟩

/-- 条件付き期待値は足し算を保つ。 -/
theorem condExp_add (X Y : Ω → ℝ) (ω : Ω) :
    condExp P obs (fun ω => X ω + Y ω) ω = condExp P obs X ω + condExp P obs Y ω := by
  unfold condExp num
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ω' _
  split_ifs <;> ring

/-- 条件付き期待値は定数倍を保つ。 -/
theorem condExp_smul (c : ℝ) (X : Ω → ℝ) (ω : Ω) :
    condExp P obs (fun ω => c * X ω) ω = c * condExp P obs X ω := by
  unfold condExp num
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ω' _
  split_ifs <;> ring

/-- 定数の条件付き期待値は、その定数である（どの状態の確率も正）。 -/
theorem condExp_const (hP : ∀ ω, 0 < P.prob ω) (c : ℝ) (ω : Ω) :
    condExp P obs (fun _ => c) ω = c := by
  have hm := (mass_pos P obs hP ω).ne'
  have key : num P obs (fun _ => c) (obs ω) = c * mass P obs (obs ω) := by
    unfold num mass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω' _
    split_ifs <;> ring
  unfold condExp
  rw [key]
  field_simp

/-- 分かっているもの（観測の関数 `g (obs ω)`）は、条件付き期待値の外に出せる。 -/
theorem condExp_mul_of_measurable (g : β → ℝ) (X : Ω → ℝ) (ω : Ω) :
    condExp P obs (fun ω' => g (obs ω') * X ω') ω = g (obs ω) * condExp P obs X ω := by
  unfold condExp num
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ω' _
  by_cases h : obs ω' = obs ω
  · rw [ite_eq_left h, ite_eq_left h]
    beta_reduce
    rw [h]
    ring
  · simp [h]

/-- 塔の性質の本体：`obs₁` が `obs` から決まる（`obs` のほうが細かい）とき、`obs₁` のブロックの上で
`condExp P obs X` を重みつきで足し合わせると、`X` を足し合わせたものに等しい。 -/
theorem block_sum_condExp (hP : ∀ ω, 0 < P.prob ω) {γ : Type*} [DecidableEq γ]
    (obs₁ : Ω → γ) (f : β → γ) (h : ∀ ω, obs₁ ω = f (obs ω)) (X : Ω → ℝ) (c : γ) :
    ∑ ω, (if obs₁ ω = c then P.prob ω * condExp P obs X ω else 0)
      = ∑ ω, (if obs₁ ω = c then P.prob ω * X ω else 0) := by
  have hA : ∀ ω, (if obs₁ ω = c then P.prob ω * condExp P obs X ω else 0)
      = ∑ ω'', (if obs₁ ω = c ∧ obs ω'' = obs ω then
          P.prob ω * (P.prob ω'' * X ω'') / mass P obs (obs ω) else 0) := by
    intro ω
    by_cases hc : obs₁ ω = c
    · simp only [hc, true_and, ite_true]
      unfold condExp num
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ω'' _
      split_ifs <;> simp
    · simp [hc]
  rw [Finset.sum_congr rfl (fun ω _ => hA ω), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω'' _
  by_cases hc : obs₁ ω'' = c
  · simp only [hc, ite_true]
    have hiff : ∀ ω, (obs₁ ω = c ∧ obs ω'' = obs ω) ↔ obs ω'' = obs ω := by
      intro ω
      constructor
      · exact fun h' => h'.2
      · intro he
        refine ⟨?_, he⟩
        rw [h ω, ← he, ← h ω'']
        exact hc
    have hm : ∀ ω, obs ω'' = obs ω → mass P obs (obs ω) = mass P obs (obs ω'') := by
      intro ω he
      rw [← he]
    have hmass : mass P obs (obs ω'') = ∑ ω, if obs ω'' = obs ω then P.prob ω else 0 := by
      unfold mass
      apply Finset.sum_congr rfl
      intro ω _
      by_cases e : obs ω'' = obs ω
      · rw [ite_eq_left e.symm, ite_eq_left e]
      · rw [ite_eq_right (fun h' => e h'.symm), ite_eq_right e]
    have hm' := (mass_pos P obs hP ω'').ne'
    calc ∑ ω, (if obs₁ ω = c ∧ obs ω'' = obs ω then
            P.prob ω * (P.prob ω'' * X ω'') / mass P obs (obs ω) else 0)
        = ∑ ω, (P.prob ω'' * X ω'' / mass P obs (obs ω''))
            * (if obs ω'' = obs ω then P.prob ω else 0) := by
          apply Finset.sum_congr rfl
          intro ω _
          by_cases he : obs ω'' = obs ω
          · rw [ite_eq_left ((hiff ω).2 he), ite_eq_left he, hm ω he]
            ring
          · rw [ite_eq_right (fun h' => he ((hiff ω).1 h')), ite_eq_right he]
            simp
      _ = (P.prob ω'' * X ω'' / mass P obs (obs ω'')) * mass P obs (obs ω'') := by
          rw [← Finset.mul_sum, ← hmass]
      _ = P.prob ω'' * X ω'' := by
          field_simp
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro ω _
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    apply hc
    rw [h ω'', h2, ← h ω]
    exact h1

/-- 塔の性質：細かい観測 `obs` で平均してから粗い観測 `obs₁` で平均しても、`obs₁` で直接平均しても
同じである（どの状態の確率も正）。 -/
theorem condExp_condExp (hP : ∀ ω, 0 < P.prob ω) {γ : Type*} [DecidableEq γ]
    (obs₁ : Ω → γ) (f : β → γ) (h : ∀ ω, obs₁ ω = f (obs ω)) (X : Ω → ℝ) (ω : Ω) :
    condExp P obs₁ (condExp P obs X) ω = condExp P obs₁ X ω := by
  change num P obs₁ (condExp P obs X) (obs₁ ω) / mass P obs₁ (obs₁ ω)
    = num P obs₁ X (obs₁ ω) / mass P obs₁ (obs₁ ω)
  congr 1
  exact block_sum_condExp P obs hP obs₁ f h X (obs₁ ω)

/-- 期待値の期待値：条件付き期待値の期待値は、元の期待値に等しい（どの状態の確率も正）。 -/
theorem expect_condExp (hP : ∀ ω, 0 < P.prob ω) (X : Ω → ℝ) :
    P.expect (condExp P obs X) = P.expect X := by
  have h := block_sum_condExp P obs hP (fun _ => ()) (fun _ => ()) (fun _ => rfl) X ()
  simpa [FinProb.expect] using h

/-- ブロックの重みつき和が `y` × ブロックの重みの合計なら、条件付き期待値は `y` である。 -/
theorem condExp_eq_of_num (hP : ∀ ω, 0 < P.prob ω) (X : Ω → ℝ) (ω : Ω) (y : ℝ)
    (h : num P obs X (obs ω) = y * mass P obs (obs ω)) : condExp P obs X ω = y := by
  have hm := (mass_pos P obs hP ω).ne'
  unfold condExp
  rw [h]
  field_simp

/-- 条件付き期待値は、有限個の和を保つ。 -/
theorem condExp_sum {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) (ω : Ω) :
    condExp P obs (fun ω' => ∑ i ∈ s, X i ω') ω = ∑ i ∈ s, condExp P obs (X i) ω := by
  unfold condExp num
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro ω' _
  split_ifs
  · rw [Finset.mul_sum]
  · simp

end CondExp

/-! ## 情報の流れとマーチンゲール -/

section Martingale

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]

/-- 情報の流れ：時点 `t` の観測 `obs t`。後の時点の観測から、前の時点の観測が決まる。 -/
structure InfoFlow (Ω β : Type*) where
  obs : ℕ → Ω → β
  refines : ∀ t, ∃ f : β → β, ∀ ω, obs t ω = f (obs (t + 1) ω)

/-- 適合：時点 `t` の値が、時点 `t` の観測だけで決まる。 -/
def Adapted (F : InfoFlow Ω β) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ t, ∃ g : β → ℝ, ∀ ω, X t ω = g (F.obs t ω)

/-- マーチンゲール：適合していて、次の時点の条件付き期待値が今の値に等しい。 -/
def IsMartingale (P : FinProb Ω) (F : InfoFlow Ω β) (X : ℕ → Ω → ℝ) : Prop :=
  Adapted F X ∧ ∀ t ω, condExp P (F.obs t) (X (t + 1)) ω = X t ω

/-- マーチンゲールの期待値は、時間によらない（どの状態の確率も正）。 -/
theorem IsMartingale.expect_eq {P : FinProb Ω} (hP : ∀ ω, 0 < P.prob ω) {F : InfoFlow Ω β}
    {X : ℕ → Ω → ℝ} (hM : IsMartingale P F X) (t : ℕ) :
    P.expect (X t) = P.expect (X 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := expect_condExp P (F.obs t) hP (X (t + 1))
    have h2 : condExp P (F.obs t) (X (t + 1)) = X t := funext (hM.2 t)
    rw [h2] at h1
    rw [← h1]
    exact ih

end Martingale

/-! ## 自己金融戦略とマーチンゲール変換 -/

section Strategy

variable {Ω β I : Type*} [Fintype Ω] [DecidableEq β] [Fintype I]

/-- 割引価格 `S t i ω` と、時点 `t` に決めて `t` から `t + 1` まで持つ量 `θ t i ω` から作る、
時点 `t` の割引価値（組み替えのあと）。 -/
def value (S θ : ℕ → I → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ := ∑ i, θ t i ω * S t i ω

/-- 自己金融：時点 `t + 1` での組み替えの前後で、価値が変わらない（お金を出し入れしない）。 -/
def SelfFinancing (S θ : ℕ → I → Ω → ℝ) : Prop :=
  ∀ t ω, ∑ i, θ (t + 1) i ω * S (t + 1) i ω = ∑ i, θ t i ω * S (t + 1) i ω

omit [Fintype Ω] in
/-- 自己金融なら、時点 `t` の割引価値は、初期の価値に各期の利得を足したものに等しい。 -/
theorem value_eq_initial_add_gains {S θ : ℕ → I → Ω → ℝ} (hsf : SelfFinancing S θ) (t : ℕ)
    (ω : Ω) :
    value S θ t ω
      = value S θ 0 ω + ∑ s ∈ Finset.range t, ∑ i, θ s i ω * (S (s + 1) i ω - S s i ω) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : value S θ (t + 1) ω = ∑ i, θ t i ω * S (t + 1) i ω := hsf t ω
    have h2 : ∑ i, θ t i ω * S (t + 1) i ω
        = value S θ t ω + ∑ i, θ t i ω * (S (t + 1) i ω - S t i ω) := by
      unfold value
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, h2, ih, Finset.sum_range_succ]
    ring

/-- マーチンゲール変換：割引価格がどれもマーチンゲールで、戦略が適合していて自己金融なら、
割引価値もマーチンゲールである。 -/
theorem value_isMartingale {P : FinProb Ω} {F : InfoFlow Ω β} {S θ : ℕ → I → Ω → ℝ}
    (hS : ∀ i, IsMartingale P F (fun t => S t i)) (hθ : ∀ i, Adapted F (fun t => θ t i))
    (hsf : SelfFinancing S θ) : IsMartingale P F (value S θ) := by
  have hθ' : ∀ i t, ∃ g : β → ℝ, ∀ ω, θ t i ω = g (F.obs t ω) := fun i t => hθ i t
  have hS' : ∀ i t, ∃ g : β → ℝ, ∀ ω, S t i ω = g (F.obs t ω) := fun i t => (hS i).1 t
  choose gθ hgθ using hθ'
  choose gS hgS using hS'
  unfold IsMartingale Adapted
  refine ⟨fun t => ⟨fun b => ∑ i, gθ i t b * gS i t b, fun ω => ?_⟩, fun t ω => ?_⟩
  · unfold value
    apply Finset.sum_congr rfl
    intro i _
    rw [hgθ i t ω, hgS i t ω]
  · have hv : value S θ (t + 1) = fun ω' => ∑ i, θ t i ω' * S (t + 1) i ω' :=
      funext fun ω' => hsf t ω'
    rw [hv, condExp_sum]
    unfold value
    apply Finset.sum_congr rfl
    intro i _
    have hf : (fun ω' => θ t i ω' * S (t + 1) i ω')
        = fun ω' => gθ i t (F.obs t ω') * S (t + 1) i ω' :=
      funext fun ω' => by rw [hgθ i t ω']
    have hm : condExp P (F.obs t) (S (t + 1) i) ω = S t i ω := (hS i).2 t ω
    rw [hf, condExp_mul_of_measurable, hm, hgθ i t ω]

/-- 同値マーチンゲール測度：どの状態にも正の確率を与え、どの資産の割引価格もマーチンゲールになる
確率。 -/
def IsMartingaleMeasure (Q : FinProb Ω) (F : InfoFlow Ω β) (S : ℕ → I → Ω → ℝ) : Prop :=
  (∀ ω, 0 < Q.prob ω) ∧ ∀ i, IsMartingale Q F (fun t => S t i)

/-- 多期間の裁定：適合した自己金融戦略で、初期の価値が（どの状態でも）0 以下、時点 `T` の価値が
どの状態でも非負で、さらに初期の価値が負か、時点 `T` の価値が正になる状態がある。 -/
def IsArbitrageT (F : InfoFlow Ω β) (S : ℕ → I → Ω → ℝ) (T : ℕ) (θ : ℕ → I → Ω → ℝ) : Prop :=
  (∀ i, Adapted F (fun t => θ t i)) ∧ SelfFinancing S θ ∧
    (∀ ω, value S θ 0 ω ≤ 0) ∧ (∀ ω, 0 ≤ value S θ T ω) ∧
    ((∃ ω, value S θ 0 ω < 0) ∨ (∃ ω, 0 < value S θ T ω))

/-- 資産価格の基本定理の易しい向き：同値マーチンゲール測度があれば、多期間でも裁定はない。 -/
theorem noArbitrage_of_martingaleMeasure {Q : FinProb Ω} {F : InfoFlow Ω β}
    {S : ℕ → I → Ω → ℝ} (hQ : IsMartingaleMeasure Q F S) (T : ℕ) (θ : ℕ → I → Ω → ℝ) :
    ¬ IsArbitrageT F S T θ := by
  rintro ⟨hθ, hsf, h0, hT, hpos⟩
  have hM := value_isMartingale hQ.2 hθ hsf
  have hE : Q.expect (value S θ T) = Q.expect (value S θ 0) := hM.expect_eq hQ.1 T
  have hE0 : Q.expect (value S θ 0) ≤ 0 := by
    unfold FinProb.expect
    apply Finset.sum_nonpos
    intro ω _
    exact mul_nonpos_of_nonneg_of_nonpos (Q.nonneg ω) (h0 ω)
  have hET : 0 ≤ Q.expect (value S θ T) := by
    unfold FinProb.expect
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (Q.nonneg ω) (hT ω)
  have hzT : Q.expect (value S θ T) = 0 := le_antisymm (hE.le.trans hE0) hET
  have hz0 : Q.expect (value S θ 0) = 0 := hE ▸ hzT
  have hVT : ∀ ω, value S θ T ω = 0 := by
    intro ω
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun ω _ => mul_nonneg (Q.nonneg ω) (hT ω))).1 hzT ω (Finset.mem_univ ω)
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (hQ.1 ω).ne'
    · exact h
  have hV0 : ∀ ω, value S θ 0 ω = 0 := by
    intro ω
    have h := (Finset.sum_eq_zero_iff_of_nonpos
      (fun ω _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg ω) (h0 ω))).1 hz0 ω
      (Finset.mem_univ ω)
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (hQ.1 ω).ne'
    · exact h
  rcases hpos with ⟨ω, hω⟩ | ⟨ω, hω⟩
  · rw [hV0 ω] at hω
    exact lt_irrefl _ hω
  · rw [hVT ω] at hω
    exact lt_irrefl _ hω

end Strategy

/-! ## 2 期間の二項モデル -/

section Binomial

/-- 1 期間の割引した倍率：上昇なら `u / R`、下降なら `d / R`（`R = 1 + r` は銀行口座の 1 期間の倍率）。 -/
noncomputable def mult (u d R : ℝ) (b : Bool) : ℝ := if b then u / R else d / R

/-- リスク中立確率（上昇の確率）`q = (R - d) / (u - d)`。 -/
noncomputable def qUp (u d R : ℝ) : ℝ := (R - d) / (u - d)

/-- 1 期間の確率：上昇（`true`）なら `q`、下降（`false`）なら `1 - q`。 -/
noncomputable def qStep (u d R : ℝ) (b : Bool) : ℝ := if b then qUp u d R else 1 - qUp u d R

theorem qUp_pos {u d R : ℝ} (hdR : d < R) (hRu : R < u) : 0 < qUp u d R :=
  div_pos (by linarith) (by linarith)

theorem qUp_lt_one {u d R : ℝ} (hdR : d < R) (hRu : R < u) : qUp u d R < 1 := by
  unfold qUp
  rw [div_lt_one (by linarith)]
  linarith

theorem qStep_pos {u d R : ℝ} (hdR : d < R) (hRu : R < u) (b : Bool) : 0 < qStep u d R b := by
  unfold qStep
  split_ifs
  · exact qUp_pos hdR hRu
  · linarith [qUp_lt_one hdR hRu]

/-- 2 期間の二項モデルの状態は `Bool × Bool`（1 期目と 2 期目の上昇・下降）。ノードごとの
リスク中立確率の積を、状態の確率とする。 -/
noncomputable def binProb (u d R : ℝ) (hdR : d < R) (hRu : R < u) : FinProb (Bool × Bool) where
  prob ω := qStep u d R ω.1 * qStep u d R ω.2
  nonneg ω := (mul_pos (qStep_pos hdR hRu ω.1) (qStep_pos hdR hRu ω.2)).le
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [qStep]
    ring

theorem binProb_pos {u d R : ℝ} (hdR : d < R) (hRu : R < u) (ω : Bool × Bool) :
    0 < (binProb u d R hdR hRu).prob ω :=
  mul_pos (qStep_pos hdR hRu ω.1) (qStep_pos hdR hRu ω.2)

/-- 割引した株価：時点 0 は `s0`、時点 1 は 1 期目の倍率、時点 2 以降は 2 期目の倍率も掛ける。 -/
noncomputable def stockPrice (s0 u d R : ℝ) : ℕ → Bool × Bool → ℝ
  | 0, _ => s0
  | 1, ω => s0 * mult u d R ω.1
  | _ + 2, ω => s0 * mult u d R ω.1 * mult u d R ω.2

/-- 2 つの資産の割引価格：`false` は銀行口座（割引価格は常に 1）、`true` は株。 -/
noncomputable def binS (s0 u d R : ℝ) (t : ℕ) (i : Bool) (ω : Bool × Bool) : ℝ :=
  if i then stockPrice s0 u d R t ω else 1

/-- 時点ごとの観測：時点 0 では何も分からず、時点 1 では 1 期目、時点 2 以降は 2 期目まで分かる。 -/
def binObs : ℕ → Bool × Bool → Option Bool × Option Bool
  | 0, _ => (none, none)
  | 1, ω => (some ω.1, none)
  | _ + 2, ω => (some ω.1, some ω.2)

/-- 2 期間の二項モデルの情報の流れ。 -/
def binFlow : InfoFlow (Bool × Bool) (Option Bool × Option Bool) where
  obs := binObs
  refines := by
    intro t
    match t with
    | 0 => exact ⟨fun _ => (none, none), fun ω => rfl⟩
    | 1 => exact ⟨fun p => (p.1, none), fun ω => rfl⟩
    | t + 2 => exact ⟨id, fun ω => rfl⟩

/-- 割引した株価は、どの時点でも、その時点までの情報の関数である。 -/
theorem binS_stock_adapted (s0 u d R : ℝ) :
    Adapted binFlow (fun t => binS s0 u d R t true) := by
  intro t
  match t with
  | 0 => exact ⟨fun _ => s0, fun ω => rfl⟩
  | 1 =>
    exact ⟨fun p => s0 * mult u d R (p.1.getD false), fun ω => rfl⟩
  | t + 2 =>
    exact ⟨fun p => s0 * mult u d R (p.1.getD false) * mult u d R (p.2.getD false),
      fun ω => rfl⟩

/-- 株の割引価格は、各時点で、次の時点の条件付き期待値が今の値に等しい。 -/
theorem binS_stock_condExp {u d R : ℝ} (s0 : ℝ) (hd : 0 < d) (hdR : d < R) (hRu : R < u)
    (t : ℕ) (ω : Bool × Bool) :
    condExp (binProb u d R hdR hRu) (binFlow.obs t) (fun ω' => binS s0 u d R (t + 1) true ω') ω
      = binS s0 u d R t true ω := by
  have hu : u - d ≠ 0 := by linarith
  have hR : R ≠ 0 := by
    have : 0 < R := by linarith
    exact this.ne'
  apply condExp_eq_of_num _ _ (binProb_pos hdR hRu)
  rcases ω with ⟨a, b⟩
  match t with
  | 0 =>
    cases a <;> cases b <;>
      simp [num, mass, binFlow, binObs, binProb, binS, stockPrice, mult, qStep, qUp,
        Fintype.sum_prod_type] <;> field_simp <;> ring
  | 1 =>
    cases a <;> cases b <;>
      simp [num, mass, binFlow, binObs, binProb, binS, stockPrice, mult, qStep, qUp,
        Fintype.sum_prod_type] <;> field_simp <;> ring
  | t + 2 =>
    cases a <;> cases b <;>
      simp [num, mass, binFlow, binObs, binProb, binS, stockPrice, mult, qStep, qUp,
        Fintype.sum_prod_type] <;> field_simp

/-- 2 期間の二項モデルで、`0 < d < R < u` なら、ノードごとのリスク中立確率の積は、
同値マーチンゲール測度である。 -/
theorem binomial2_isMartingaleMeasure {u d R : ℝ} (s0 : ℝ) (hd : 0 < d) (hdR : d < R)
    (hRu : R < u) : IsMartingaleMeasure (binProb u d R hdR hRu) binFlow (binS s0 u d R) := by
  refine ⟨binProb_pos hdR hRu, fun i => ?_⟩
  cases i
  · -- 銀行口座：割引価格は常に 1
    unfold IsMartingale Adapted
    refine ⟨fun t => ⟨fun _ => 1, fun ω => rfl⟩, fun t ω => ?_⟩
    change condExp (binProb u d R hdR hRu) (binFlow.obs t)
      (fun ω' => binS s0 u d R (t + 1) false ω') ω = binS s0 u d R t false ω
    have h : (fun ω' => binS s0 u d R (t + 1) false ω') = fun _ => 1 := rfl
    rw [h, condExp_const _ _ (binProb_pos hdR hRu)]
    rfl
  · -- 株
    exact ⟨binS_stock_adapted s0 u d R, fun t ω => binS_stock_condExp s0 hd hdR hRu t ω⟩

/-- 2 期間の二項モデルは、`0 < d < R < u` なら、どの戦略でも裁定がない。 -/
theorem binomial2_noArbitrage {u d R : ℝ} (s0 : ℝ) (hd : 0 < d) (hdR : d < R) (hRu : R < u)
    (T : ℕ) (θ : ℕ → Bool → Bool × Bool → ℝ) :
    ¬ IsArbitrageT binFlow (binS s0 u d R) T θ :=
  noArbitrage_of_martingaleMeasure (binomial2_isMartingaleMeasure s0 hd hdR hRu) T θ

/-- 後ろ向きの帰納の 1 段：1 期目の結果 `a` のもとでの、2 期目の割引ペイオフ `H` のリスク中立の平均。 -/
noncomputable def backward1 (u d R : ℝ) (H : Bool × Bool → ℝ) (a : Bool) : ℝ :=
  qStep u d R true * H (a, true) + qStep u d R false * H (a, false)

/-- 後ろ向きの帰納の最後の段：時点 0 の価値。 -/
noncomputable def backward0 (u d R : ℝ) (H : Bool × Bool → ℝ) : ℝ :=
  qStep u d R true * backward1 u d R H true + qStep u d R false * backward1 u d R H false

/-- 後ろ向きの帰納の 1 段は、時点 1 の観測についての条件付き期待値である。 -/
theorem binomial2_backward1_eq_condExp {u d R : ℝ} (hdR : d < R) (hRu : R < u)
    (H : Bool × Bool → ℝ) (ω : Bool × Bool) :
    condExp (binProb u d R hdR hRu) (binFlow.obs 1) H ω = backward1 u d R H ω.1 := by
  apply condExp_eq_of_num _ _ (binProb_pos hdR hRu)
  rcases ω with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [num, mass, binFlow, binObs, binProb, backward1, qStep, Fintype.sum_prod_type] <;> ring

/-- 後ろ向きの帰納で求めた時点 0 の価値は、割引した支払い `H` のリスク中立の期待値に等しい。 -/
theorem binomial2_backward_eq_expect {u d R : ℝ} (hdR : d < R) (hRu : R < u)
    (H : Bool × Bool → ℝ) :
    backward0 u d R H = (binProb u d R hdR hRu).expect H := by
  simp [backward0, backward1, FinProb.expect, binProb, Fintype.sum_prod_type]
  ring

end Binomial

end LagrangeAcademy.Ch13

end
