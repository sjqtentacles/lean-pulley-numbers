import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import PulleyNumbers.Strands

/-!
# The strand-product bound

The ratio of a rig is at most the product, over its ropes, of the number of
strands of each rope, and at least the reciprocal of that product. In
particular a rig with at most `n` pulleys has ratio between `2 ^ (-n)` and
`2 ^ n`.

The proof follows the paper. The forces of the ropes on the load and on the
floating pulleys form a square matrix `M`, one row for each rope. Equilibrium
says that the tensions, as a row vector, send `M` to `(W, 0, …, 0)`, where `W`
is the force on the load. Multiplying by the adjugate gives
`det M * t₀ = W * D`, where `t₀` is the tension in the hand and `D` is the
determinant that the certificate checks to be nonzero. Each row of `M` is a sum
of strand vectors, so `det M` is a sum of determinants of matrices whose rows
are strand vectors, and each of those is `0`, `1` or `-1`.

This file uses Mathlib for determinants. `Strands.lean` supplies the facts about
ropes and uses only core Lean.
-/

open Finset

namespace PulleyNumbers

/-! ### Matrices whose rows are edge vectors -/

theorem isEdge_zero {α : Type} : IsEdge (fun _ : α => (0 : ℤ)) :=
  ⟨fun _ => Or.inl rfl, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem IsEdge.comp {α β : Type} {w : α → ℤ} (hw : IsEdge w) {f : β → α}
    (hf : Function.Injective f) : IsEdge (fun b => w (f b)) :=
  ⟨fun b => hw.1 (f b), fun _ _ hx hy => hf (hw.2.1 _ _ hx hy),
    fun _ _ hx hy => hf (hw.2.2 _ _ hx hy)⟩

/-- An edge vector either sums to zero or has exactly one nonzero entry. -/
theorem IsEdge.sum_eq_zero_or {n : ℕ} {w : Fin n → ℤ} (hw : IsEdge w) :
    (∑ j, w j = 0) ∨ ∃ j, |w j| = 1 ∧ ∀ j', j' ≠ j → w j' = 0 := by
  obtain ⟨h01, hpos, hneg⟩ := hw
  by_cases ha : ∃ a, w a = 1 <;> by_cases hb : ∃ b, w b = -1
  · obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    left
    have hw' : ∀ j, w j = (if j = a then 1 else 0) + (if j = b then -1 else 0) := by
      intro j
      by_cases hja : j = a <;> by_cases hjb : j = b
      · subst hja; subst hjb; omega
      · subst hja; simp [hjb, ha]
      · subst hjb; simp [hja, hb]
      · rcases h01 j with h | h | h
        · simp [hja, hjb, h]
        · exact absurd (hpos _ _ h ha) hja
        · exact absurd (hneg _ _ h hb) hjb
    simp [hw', Finset.sum_add_distrib]
  · obtain ⟨a, ha⟩ := ha
    right
    refine ⟨a, by simp [ha], fun j hj => ?_⟩
    rcases h01 j with h | h | h
    · exact h
    · exact absurd (hpos _ _ h ha) hj
    · exact absurd ⟨j, h⟩ hb
  · obtain ⟨b, hb⟩ := hb
    right
    refine ⟨b, by simp [hb], fun j hj => ?_⟩
    rcases h01 j with h | h | h
    · exact h
    · exact absurd ⟨j, h⟩ ha
    · exact absurd (hneg _ _ h hb) hj
  · left
    apply Finset.sum_eq_zero
    intro j _
    rcases h01 j with h | h | h
    · exact h
    · exact absurd ⟨j, h⟩ ha
    · exact absurd ⟨j, h⟩ hb

/-- A square matrix whose rows are edge vectors has determinant `0`, `1` or `-1`. -/
theorem abs_det_le_one_of_isEdge : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    (∀ i, IsEdge (A i)) → |A.det| ≤ 1
  | 0, A, _ => by simp
  | n + 1, A, hA => by
    by_cases h : ∀ i, ∑ j, A i j = 0
    · have hdet : A.det = 0 := by
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨fun _ => 1, ?_, ?_⟩
        · intro hv
          have := congrFun hv 0
          simp at this
        · ext i
          simp [Matrix.mulVec, dotProduct, h i]
      simp [hdet]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rcases (hA i).sum_eq_zero_or with h0 | ⟨j, hj, hrest⟩
      · exact absurd h0 hi
      · rw [Matrix.det_succ_row A i, Finset.sum_eq_single j]
        · have ih := abs_det_le_one_of_isEdge n (A.submatrix i.succAbove j.succAbove)
            (fun k => (hA (i.succAbove k)).comp Fin.succAbove_right_injective)
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hj, one_mul]
          exact ih
        · intro j' _ hj'
          simp [hrest j' hj']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'

/-- If every row of a square matrix is a sum of `L i` edge vectors, its
determinant is at most the product of the `L i`. -/
theorem abs_det_le_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (L : Fin n → ℕ)
    (g : Fin n → ℕ → Fin n → ℤ) (hg : ∀ i s, IsEdge (g i s))
    (hA : ∀ i, A i = ∑ s ∈ range (L i), g i s) : |A.det| ≤ ∏ i, (L i : ℤ) := by
  have hA' : A = fun i => ∑ s ∈ range (L i), g i s := funext hA
  have hexp : A.det = ∑ r ∈ Fintype.piFinset (fun i => range (L i)),
      Matrix.det (fun i => g i (r i)) := by
    rw [hA']
    exact (Matrix.detRowAlternating (R := ℤ) (n := Fin n)).toMultilinearMap.map_sum_finset g
      (fun i => range (L i))
  rw [hexp]
  calc |∑ r ∈ Fintype.piFinset (fun i => range (L i)), Matrix.det (fun i => g i (r i))|
      ≤ ∑ r ∈ Fintype.piFinset (fun i => range (L i)), |Matrix.det (fun i => g i (r i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Fintype.piFinset (fun i => range (L i)), (1 : ℤ) :=
        Finset.sum_le_sum (fun r _ => abs_det_le_one_of_isEdge n _ (fun i => hg i (r i)))
    _ = ∏ i, (L i : ℤ) := by
        simp [Fintype.card_piFinset]

/-! ### Equilibrium and the adjugate -/

/-- If the row vector `t` sends `M` to `(W, 0, …, 0)`, then `det M * t 0` is `W`
times the determinant of `M` without its first row and column. -/
theorem det_mul_eq {F : ℕ} (M : Matrix (Fin (F + 1)) (Fin (F + 1)) ℤ) (t : Fin (F + 1) → ℤ)
    (W : ℤ) (h0 : ∑ k, t k * M k 0 = W) (hs : ∀ c : Fin F, ∑ k, t k * M k c.succ = 0) :
    M.det * t 0 = W * (M.submatrix Fin.succ Fin.succ).det := by
  have hv : Matrix.vecMul t M = Pi.single 0 W := by
    ext c
    refine Fin.cases ?_ (fun c => ?_) c
    · simpa [Matrix.vecMul, dotProduct] using h0
    · simpa [Matrix.vecMul, dotProduct, Fin.succ_ne_zero] using hs c
  have h1 : Matrix.vecMul (Matrix.vecMul t M) M.adjugate = M.det • t := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h2 := congrFun h1 0
  rw [hv, Matrix.single_vecMul] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have h3 : M.adjugate 0 0 = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero]
  change W * M.adjugate 0 0 = M.det * t 0 at h2
  rw [h3] at h2
  exact h2.symm

/-! ### The checker's determinant is the determinant -/

theorem list_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ c ∈ range n, f c := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem sign_eq_neg_one_pow (c : ℕ) : (if c % 2 == 0 then (1 : ℤ) else -1) = (-1) ^ c := by
  rcases Nat.even_or_odd c with h | h
  · have : c % 2 = 0 := Nat.even_iff.mp h
    simp [this, h.neg_one_pow]
  · have : c % 2 = 1 := Nat.odd_iff.mp h
    simp [this, h.neg_one_pow]

theorem detAux_eq_det : ∀ (n : ℕ) (M : ℕ → ℕ → ℤ),
    detAux n M = (Matrix.of fun (i j : Fin n) => M i j).det
  | 0, M => by simp [detAux]
  | n + 1, M => by
    rw [detAux, foldl_add_eq_sum, zero_add, list_sum_range, Finset.sum_range,
      Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro c _
    rw [sign_eq_neg_one_pow, detAux_eq_det n]
    congr 1
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
    congr 1
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split <;> simp

/-! ### From lists to sums over `Fin` -/

theorem zip_sum {α β : Type} (da : α) (db : β) (f : α × β → ℤ) :
    ∀ (as : List α) (bs : List β) (m : ℕ), as.length = m → bs.length = m →
      ((as.zip bs).map f).sum = ∑ k : Fin m, f (as.getD k da, bs.getD k db)
  | [], _, m, ha, _ => by
    subst ha
    simp
  | a :: as, [], m, ha, hb => by
    simp at ha hb
    omega
  | a :: as, b :: bs, m, ha, hb => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨as.length, by simpa using ha.symm⟩
    have ih := zip_sum da db f as bs m (by simpa using ha) (by simpa using hb)
    simp [Fin.sum_univ_succ, ih]

theorem map_sum_fin {α : Type} (d : α) (f : α → ℕ) :
    ∀ (l : List α) (m : ℕ), l.length = m → (l.map f).sum = ∑ k : Fin m, f (l.getD k d)
  | [], m, h => by
    subst h
    simp
  | a :: l, m, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨l.length, by simpa using h.symm⟩
    simp [Fin.sum_univ_succ, map_sum_fin d f l m (by simpa using h)]

theorem map_prod_fin {α : Type} (d : α) (f : α → ℕ) :
    ∀ (l : List α) (m : ℕ), l.length = m → (l.map f).prod = ∏ k : Fin m, f (l.getD k d)
  | [], m, h => by
    subst h
    simp
  | a :: l, m, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨l.length, by simpa using h.symm⟩
    simp [Fin.prod_univ_succ, map_prod_fin d f l m (by simpa using h)]

theorem map_sum_range (l : List (Node → ℤ)) (x : Node) :
    (l.map (fun w => w x)).sum = ∑ s ∈ range l.length, l.getD s (fun _ => 0) x := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp [add_comm]

/-! ### The bound -/

/-- Product over the ropes of the number of strands of each. -/
def FullRig.strandProduct (r : FullRig) : ℕ :=
  (r.ropes.map (fun rope => (strands rope).length)).prod

/-- The body that column `c` of the force matrix stands for: the load, then the
floating pulleys. -/
def colNode {F : ℕ} (c : Fin (F + 1)) : Node :=
  Fin.cases Node.load (fun i => Node.floating i) c

theorem colNode_injective {F : ℕ} : Function.Injective (colNode (F := F)) := by
  intro a b h
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ b => simp [colNode] at h
  | succ a =>
    induction b using Fin.cases with
    | zero => simp [colNode] at h
    | succ b =>
      simp only [colNode, Fin.cases_succ, Node.floating.injEq] at h
      exact congrArg Fin.succ (Fin.ext h)

/-- **Strand-product bound.** If a certificate says that a rig lifts `num / den`
times the hand force, then `num / den = p / q` for positive whole numbers `p` and
`q` that are both at most the product of the numbers of strands of its ropes. -/
theorem certifies_strand_quotient {v : Variant} {r : FullRig} {n : ℕ} {ts : List ℤ}
    {hs : List ℕ} {num den : ℕ} (h : certifies v r n ts hs num den = true) :
    ∃ p q : ℕ, 0 < p ∧ p ≤ r.strandProduct ∧ 0 < q ∧ q ≤ r.strandProduct
      ∧ num * q = den * p := by
  have cf := certFacts h
  obtain ⟨F, ropes⟩ := r
  -- notation
  let rope : ℕ → List Tok := fun k => ropes.getD k []
  let t : Fin (F + 1) → ℤ := fun k => ts.getD k 0
  let L : Fin (F + 1) → ℕ := fun k => (strands (rope k)).length
  let g : Fin (F + 1) → ℕ → Fin (F + 1) → ℤ :=
    fun k s c => (strands (rope k)).getD s (fun _ => 0) (colNode c)
  let M : Matrix (Fin (F + 1)) (Fin (F + 1)) ℤ :=
    Matrix.of fun k c => strandSum (rope k) (colNode c)
  have hlen := cf.ropes_length
  have htlen := cf.ts_length
  -- each rope of the list is well shaped and passes the direction rules
  have hmem : ∀ k : Fin (F + 1), rope k ∈ ropes := by
    intro k
    have hk : (k : ℕ) < ropes.length := by rw [hlen]; exact k.isLt
    simp [rope, List.getD_eq_getElem?_getD, hk]
  -- rows of `M` are sums of edge vectors
  have hg : ∀ k s, IsEdge (g k s) := by
    intro k s
    by_cases hs : s < (strands (rope k)).length
    · have hw : (strands (rope k)).getD s (fun _ => 0) ∈ strands (rope k) := by
        simp [List.getD_eq_getElem?_getD, hs]
      exact (isEdge_of_scan (cf.scan_ok _ (hmem k)) _ hw).comp colNode_injective
    · have hw : (strands (rope k)).getD s (fun _ => 0) = fun _ => 0 := by
        simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hs]
      simp only [g, hw]
      exact isEdge_zero
  have hM : ∀ k, M k = ∑ s ∈ range (L k), g k s := by
    intro k
    ext c
    simp only [M, Matrix.of_apply, strandSum, map_sum_range, Finset.sum_apply, g, L]
  -- sums over the list of ropes as sums over `Fin (F + 1)`
  have hsum : ∀ x : Node, ((ropes.zip ts).map (fun p => p.2 * strandSum p.1 x)).sum
      = ∑ k, t k * strandSum (rope k) x := by
    intro x
    exact zip_sum [] 0 (fun p => p.2 * strandSum p.1 x) ropes ts (F + 1) hlen htlen
  -- equilibrium
  set W : ℤ := ∑ k, t k * M k 0 with hW
  have hbal : ∀ c : Fin F, ∑ k, t k * M k c.succ = 0 := by
    intro c
    have := cf.balance c c.isLt
    rw [hsum] at this
    simpa [M, colNode] using this
  have hratio : W.natAbs * den = num * (t 0).natAbs := by
    have := cf.ratio
    rw [hsum] at this
    have ht0 : ts.headD 0 = t 0 := by
      cases ts <;> simp [t]
    rw [ht0] at this
    simpa [hW, M, colNode] using this
  have ht0 : 0 < t 0 := by
    apply cf.ts_pos
    have hk : 0 < ts.length := by rw [htlen]; exact Nat.succ_pos F
    simp [t, List.getD_eq_getElem?_getD, hk]
  -- the determinant checked by the certificate
  set D : ℤ := (M.submatrix Fin.succ Fin.succ).det with hD
  have hD0 : D ≠ 0 := by
    have := cf.det_ne
    rw [detAux_eq_det] at this
    have heq : (Matrix.of fun (i k : Fin F) => strandSum (ropes.getD (↑k + 1) []) (Node.floating ↑i))
        = (M.submatrix Fin.succ Fin.succ).transpose := by
      ext i k
      simp [M, colNode, rope]
    rw [heq, Matrix.det_transpose] at this
    exact this
  have hkey : M.det * t 0 = W * D := det_mul_eq M t W rfl hbal
  -- the two determinants are bounded by the strand product
  have hL1 : ∀ k, 1 ≤ L k := by
    intro k
    simp only [L]
    rw [strands_length (cf.shape _ (hmem k))]
    exact Nat.succ_pos _
  have hprod : ((FullRig.mk F ropes).strandProduct : ℤ) = ∏ k, (L k : ℤ) := by
    have := map_prod_fin [] (fun rope => (strands rope).length) ropes (F + 1) hlen
    simp only [FullRig.strandProduct, this, Nat.cast_prod, L, rope]
  have hdetM : |M.det| ≤ ∏ k, (L k : ℤ) := abs_det_le_prod M L g hg hM
  have hdetD : |D| ≤ ∏ k, (L k : ℤ) := by
    have h1 : |D| ≤ ∏ k : Fin F, (L k.succ : ℤ) := by
      refine abs_det_le_prod (M.submatrix Fin.succ Fin.succ) (fun k => L k.succ)
        (fun k s c => g k.succ s c.succ)
        (fun k s => (hg k.succ s).comp (Fin.succ_injective _)) (fun k => ?_)
      ext c
      have := congrFun (hM k.succ) c.succ
      simpa [Finset.sum_apply] using this
    have h2 : (1 : ℤ) ≤ (L 0 : ℤ) := by exact_mod_cast hL1 0
    have h3 : (0 : ℤ) ≤ ∏ k : Fin F, (L k.succ : ℤ) :=
      Finset.prod_nonneg (fun k _ => by positivity)
    rw [Fin.prod_univ_succ]
    nlinarith
  set P : ℤ := ∏ k, (L k : ℤ) with hP
  -- arithmetic
  have hW0 : |W| * den = num * t 0 := by
    have h1 : ((W.natAbs * den : ℕ) : ℤ) = ((num * (t 0).natAbs : ℕ) : ℤ) := by rw [hratio]
    push_cast at h1
    rw [abs_of_pos ht0] at h1
    exact h1
  have habs : |M.det| * t 0 = |W| * |D| := by
    calc |M.det| * t 0 = |M.det| * |t 0| := by rw [abs_of_pos ht0]
      _ = |M.det * t 0| := (abs_mul _ _).symm
      _ = |W * D| := by rw [hkey]
      _ = |W| * |D| := abs_mul _ _
  have hD1 : 1 ≤ |D| := Int.one_le_abs hD0
  have hnum : (0 : ℤ) < num := by exact_mod_cast cf.num_pos
  have hden : (0 : ℤ) < den := by exact_mod_cast cf.den_pos
  have hWpos : 0 < |W| := by
    have : 0 < |W| * den := by rw [hW0]; exact mul_pos hnum ht0
    by_contra hneg
    have h0 : |W| = 0 := le_antisymm (not_lt.mp hneg) (abs_nonneg W)
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  have hM1 : 1 ≤ |M.det| := by
    apply Int.one_le_abs
    intro h0
    rw [h0, zero_mul] at hkey
    have : W * D ≠ 0 := mul_ne_zero (abs_pos.mp hWpos) hD0
    exact this hkey.symm
  have hcross : (num : ℤ) * |D| = den * |M.det| := by
    have h1 : (num : ℤ) * |D| * t 0 = den * |M.det| * t 0 := by
      calc (num : ℤ) * |D| * t 0 = num * t 0 * |D| := by ring
        _ = |W| * den * |D| := by rw [hW0]
        _ = den * (|W| * |D|) := by ring
        _ = den * (|M.det| * t 0) := by rw [habs]
        _ = den * |M.det| * t 0 := by ring
    exact mul_right_cancel₀ ht0.ne' h1
  refine ⟨M.det.natAbs, D.natAbs, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.natAbs_pos.mpr (fun h0 => by rw [h0] at hM1; simp at hM1)
  · have : ((M.det.natAbs : ℕ) : ℤ) ≤ ((FullRig.mk F ropes).strandProduct : ℤ) := by
      rw [Int.natCast_natAbs, hprod]
      exact hdetM
    exact_mod_cast this
  · exact Int.natAbs_pos.mpr hD0
  · have : ((D.natAbs : ℕ) : ℤ) ≤ ((FullRig.mk F ropes).strandProduct : ℤ) := by
      rw [Int.natCast_natAbs, hprod]
      exact hdetD
    exact_mod_cast this
  · have : ((num * D.natAbs : ℕ) : ℤ) = ((den * M.det.natAbs : ℕ) : ℤ) := by
      push_cast
      exact hcross
    exact_mod_cast this

/-- The ratio of a certified rig is at most the product of the numbers of
strands of its ropes, and at least the reciprocal of that product. -/
theorem certifies_strand_bound {v : Variant} {r : FullRig} {n : ℕ} {ts : List ℤ} {hs : List ℕ}
    {num den : ℕ} (h : certifies v r n ts hs num den = true) :
    num ≤ r.strandProduct * den ∧ den ≤ r.strandProduct * num := by
  obtain ⟨p, q, hp, hpP, hq, hqP, hpq⟩ := certifies_strand_quotient h
  constructor
  · calc num ≤ num * q := Nat.le_mul_of_pos_right num hq
      _ = den * p := hpq
      _ ≤ den * r.strandProduct := Nat.mul_le_mul_left den hpP
      _ = r.strandProduct * den := Nat.mul_comm _ _
  · calc den ≤ den * p := Nat.le_mul_of_pos_right den hp
      _ = num * q := hpq.symm
      _ ≤ num * r.strandProduct := Nat.mul_le_mul_left num hqP
      _ = r.strandProduct * num := Nat.mul_comm _ _

theorem prod_strands_le : ∀ (ropes : List (List Tok)), (∀ rope ∈ ropes, ropeShape rope = true) →
    (ropes.map (fun rope => (strands rope).length)).prod
      ≤ 2 ^ (ropes.map (fun rope => (rope.filter Tok.isMid).length)).sum
  | [], _ => by simp
  | rope :: ropes, h => by
    have ih := prod_strands_le ropes (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h1 := strands_length (h rope List.mem_cons_self)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, h1]
    exact Nat.mul_le_mul Nat.lt_two_pow_self ih

/-- The strand product of a certified rig with at most `n` pulleys is at most `2 ^ n`. -/
theorem strandProduct_le_two_pow {v : Variant} {r : FullRig} {n : ℕ} {ts : List ℤ} {hs : List ℕ}
    {num den : ℕ} (h : certifies v r n ts hs num den = true) : r.strandProduct ≤ 2 ^ n := by
  have cf := certFacts h
  exact Nat.le_trans (prod_strands_le r.ropes cf.shape)
    (Nat.pow_le_pow_right (by norm_num) cf.mids_le)

/-- **No rig with at most `n` pulleys lifts more than `2 ^ n` times the hand force.** -/
theorem Achievable.le_two_pow {v : Variant} {n num den : ℕ} (h : Achievable v n num den) :
    num ≤ 2 ^ n * den := by
  obtain ⟨r, ts, hs, hc⟩ := h
  exact Nat.le_trans (certifies_strand_bound hc).1
    (Nat.mul_le_mul_right den (strandProduct_le_two_pow hc))

/-- **No rig with at most `n` pulleys has ratio below `2 ^ (-n)`.** -/
theorem Achievable.two_pow_ge {v : Variant} {n num den : ℕ} (h : Achievable v n num den) :
    den ≤ 2 ^ n * num := by
  obtain ⟨r, ts, hs, hc⟩ := h
  exact Nat.le_trans (certifies_strand_bound hc).2
    (Nat.mul_le_mul_right num (strandProduct_le_two_pow hc))

/-- **Every ratio of a rig with at most `n` pulleys is a fraction `p / q` with
`1 ≤ p, q ≤ 2 ^ n`.** -/
theorem Achievable.quotient {v : Variant} {n num den : ℕ} (h : Achievable v n num den) :
    ∃ p q : ℕ, 0 < p ∧ p ≤ 2 ^ n ∧ 0 < q ∧ q ≤ 2 ^ n ∧ num * q = den * p := by
  obtain ⟨r, ts, hs, hc⟩ := h
  obtain ⟨p, q, hp, hpP, hq, hqP, hpq⟩ := certifies_strand_quotient hc
  have hP := strandProduct_le_two_pow hc
  exact ⟨p, q, hp, Nat.le_trans hpP hP, hq, Nat.le_trans hqP hP, hpq⟩

/-! ### A rope over two or more sheaves -/

theorem four_mul_succ_le (m : ℕ) (h : 2 ≤ m) : 4 * (m + 1) ≤ 3 * 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

theorem long_aux1 (m P S : ℕ) (a : 4 * (m + 1) ≤ 3 * 2 ^ m) (b : P ≤ 2 ^ S) :
    4 * ((m + 1) * P) ≤ 3 * (2 ^ m * 2 ^ S) := by
  calc 4 * ((m + 1) * P) = 4 * (m + 1) * P := by ring
    _ ≤ 3 * 2 ^ m * 2 ^ S := Nat.mul_le_mul a b
    _ = 3 * (2 ^ m * 2 ^ S) := by ring

theorem long_aux2 (m P S : ℕ) (a : m + 1 ≤ 2 ^ m) (b : 4 * P ≤ 3 * 2 ^ S) :
    4 * ((m + 1) * P) ≤ 3 * (2 ^ m * 2 ^ S) := by
  calc 4 * ((m + 1) * P) = (m + 1) * (4 * P) := by ring
    _ ≤ 2 ^ m * (3 * 2 ^ S) := Nat.mul_le_mul a b
    _ = 3 * (2 ^ m * 2 ^ S) := by ring

theorem prod_strands_le_of_long : ∀ (ropes : List (List Tok)),
    (∀ rope ∈ ropes, ropeShape rope = true) →
    (∃ rope ∈ ropes, 2 ≤ (rope.filter Tok.isMid).length) →
    4 * (ropes.map (fun rope => (strands rope).length)).prod
      ≤ 3 * 2 ^ (ropes.map (fun rope => (rope.filter Tok.isMid).length)).sum
  | [], _, hl => by
    obtain ⟨_, hm, _⟩ := hl
    simp at hm
  | rope :: ropes, h, hl => by
    have h1 := strands_length (h rope List.mem_cons_self)
    have hrest : ∀ x ∈ ropes, ropeShape x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, h1]
    by_cases hr : 2 ≤ (rope.filter Tok.isMid).length
    · exact long_aux1 _ _ _ (four_mul_succ_le _ hr) (prod_strands_le ropes hrest)
    · obtain ⟨x, hx, hx2⟩ := hl
      have hx' : x ∈ ropes := by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd hx2 hr
        · exact h'
      exact long_aux2 _ _ _ Nat.lt_two_pow_self (prod_strands_le_of_long ropes hrest ⟨x, hx', hx2⟩)

/-- **A rig with a rope over two or more sheaves has ratio at most `3 * 2 ^ (n - 2)`.**
The statement is multiplied by `4` to avoid subtraction. -/
theorem certifies_le_of_long_rope {v : Variant} {r : FullRig} {n : ℕ} {ts : List ℤ} {hs : List ℕ}
    {num den : ℕ} (h : certifies v r n ts hs num den = true)
    (hl : ∃ rope ∈ r.ropes, 2 ≤ (rope.filter Tok.isMid).length) :
    4 * num ≤ 3 * 2 ^ n * den := by
  have cf := certFacts h
  have h1 : 4 * r.strandProduct ≤ 3 * 2 ^ n :=
    Nat.le_trans (prod_strands_le_of_long r.ropes cf.shape hl)
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) cf.mids_le))
  calc 4 * num ≤ 4 * (r.strandProduct * den) := Nat.mul_le_mul_left 4 (certifies_strand_bound h).1
    _ = 4 * r.strandProduct * den := by ring
    _ ≤ 3 * 2 ^ n * den := Nat.mul_le_mul_right den h1

end PulleyNumbers
