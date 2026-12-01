import PulleyNumbers.Model

/-!
# Strands

A rope is a list of tokens, and a *strand* is the straight piece of rope between
two neighbouring tokens. This file proves the facts about strands that the
strand-product bound needs. It uses only core Lean.

* `ropeForce_eq_strands`: the force of a well-shaped rope on a node is its
  tension times the sum, over its strands, of a vector attached to each strand.
* `isEdge_of_scan`: if the rope passes the direction rules, each of those
  vectors has entries `0`, `1`, `-1`, with at most one `1` and at most one `-1`.
* `strands_length`: a well-shaped rope has one more strand than it has sheaves.
* `mids_le_pulleys`: the sheaves of all ropes together number at most the
  pulleys of the rig.
-/

namespace PulleyNumbers

/-! ### The force of a rope as a sum over its tokens -/

/-- Pull of a token on node `x`, counted once: `1` or `-1` if the token touches `x`. -/
def Tok.half (t : Tok) (x : Node) : Int :=
  match t with
  | .tie n up => if n = x then (if up then 1 else -1) else 0
  | .over n up => if n = x then (if up then 1 else -1) else 0
  | _ => 0

/-- Force per unit of tension that a token exerts on node `x`. -/
def Tok.force (t : Tok) (x : Node) : Int :=
  match t with
  | .tie n up => if n = x then (if up then 1 else -1) else 0
  | .over n up => if n = x then 2 * (if up then 1 else -1) else 0
  | _ => 0

theorem Tok.force_of_isEnd {t : Tok} (h : t.isEnd = true) (x : Node) : t.force x = t.half x := by
  cases t <;> simp_all [Tok.isEnd, Tok.force, Tok.half]

theorem Tok.force_of_isMid {t : Tok} (h : t.isMid = true) (x : Node) :
    t.force x = t.half x + t.half x := by
  cases t <;> simp_all [Tok.isMid, Tok.force, Tok.half]
  split <;> omega

theorem Tok.not_isMid_of_isEnd {t : Tok} (h : t.isEnd = true) : t.isMid = false := by
  cases t <;> simp_all [Tok.isEnd, Tok.isMid]

theorem foldl_force_acc (r : Rope) (t : Int) (n : Node) (a : Int) :
    r.foldl (fun acc c => if c.node = n then acc + c.coeff * t else acc) a
      = a + ropeForce r t n := by
  induction r generalizing a with
  | nil => simp [ropeForce]
  | cons c r ih =>
    simp only [ropeForce, List.foldl_cons]
    rw [ih, ih (if c.node = n then 0 + c.coeff * t else 0)]
    split <;> omega

theorem ropeForce_cons (c : Contact) (r : Rope) (t : Int) (n : Node) :
    ropeForce (c :: r) t n = (if c.node = n then c.coeff * t else 0) + ropeForce r t n := by
  have h := foldl_force_acc r t n (if c.node = n then 0 + c.coeff * t else 0)
  simp only [ropeForce, List.foldl_cons] at h ⊢
  rw [h]
  split <;> omega

/-- Sum of the token forces of a rope on node `x`. -/
def forceSum (rope : List Tok) (x : Node) : Int :=
  (rope.map (fun t => t.force x)).sum

theorem ropeForce_filterMap (rope : List Tok) (t : Int) (x : Node) :
    ropeForce (rope.filterMap Tok.contact?) t x = t * forceSum rope x := by
  induction rope with
  | nil => simp [ropeForce, forceSum]
  | cons tok rest ih =>
    have hs : forceSum (tok :: rest) x = tok.force x + forceSum rest x := by
      simp [forceSum]
    rw [hs, Int.mul_add, ← ih]
    cases tok with
    | anchor =>
      have hf : (Tok.anchor :: rest).filterMap Tok.contact? = rest.filterMap Tok.contact? := rfl
      simp [hf, Tok.force]
    | hand =>
      have hf : (Tok.hand :: rest).filterMap Tok.contact? = rest.filterMap Tok.contact? := rfl
      simp [hf, Tok.force]
    | redirect =>
      have hf : (Tok.redirect :: rest).filterMap Tok.contact? = rest.filterMap Tok.contact? := rfl
      simp [hf, Tok.force]
    | tie n up =>
      have hf : (Tok.tie n up :: rest).filterMap Tok.contact?
          = ⟨n, false, up⟩ :: rest.filterMap Tok.contact? := rfl
      rw [hf, ropeForce_cons]
      by_cases h : n = x <;> cases up <;> simp [h, Tok.force, Contact.coeff] <;> omega
    | over n up =>
      have hf : (Tok.over n up :: rest).filterMap Tok.contact?
          = ⟨n, true, up⟩ :: rest.filterMap Tok.contact? := rfl
      rw [hf, ropeForce_cons]
      by_cases h : n = x <;> cases up <;> simp [h, Tok.force, Contact.coeff] <;> omega

/-! ### Strands -/

/-- One vector for each strand of a rope: the pulls of its two end tokens, each counted once. -/
def strands : List Tok → List (Node → Int)
  | a :: b :: rest => (fun x => a.half x + b.half x) :: strands (b :: rest)
  | _ => []

/-- Sum of the strand vectors of a rope at node `x`. -/
def strandSum (rope : List Tok) (x : Node) : Int :=
  ((strands rope).map (fun w => w x)).sum

theorem strandSum_go (x : Node) : ∀ (rest : List Tok) (a : Tok), ropeShape.go rest = true →
    strandSum (a :: rest) x = a.half x + forceSum rest x
  | [], _, h => by simp [ropeShape.go] at h
  | [z], a, h => by
    simp only [ropeShape.go] at h
    simp [strandSum, strands, forceSum, Tok.force_of_isEnd h]
  | m :: z :: rest, a, h => by
    simp only [ropeShape.go, Bool.and_eq_true] at h
    have ih := strandSum_go x (z :: rest) m h.2
    have hm := Tok.force_of_isMid h.1 x
    simp only [strandSum, strands, forceSum, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The force of a rope with tension `t` on node `x` is `t` times the sum of its strand vectors. -/
theorem ropeForce_eq_strands {rope : List Tok} (h : ropeShape rope = true) (t : Int) (x : Node) :
    ropeForce (rope.filterMap Tok.contact?) t x = t * strandSum rope x := by
  rw [ropeForce_filterMap]
  cases rope with
  | nil => simp [ropeShape] at h
  | cons a rest =>
    simp only [ropeShape, Bool.and_eq_true] at h
    rw [strandSum_go x rest a h.2]
    have ha := Tok.force_of_isEnd h.1 x
    simp only [forceSum, List.map_cons, List.sum_cons]
    rw [ha]

theorem strands_length_go : ∀ (rest : List Tok) (a : Tok), ropeShape.go rest = true →
    (strands (a :: rest)).length = (rest.filter Tok.isMid).length + 1
  | [], _, h => by simp [ropeShape.go] at h
  | [z], a, h => by
    simp only [ropeShape.go] at h
    simp [strands, Tok.not_isMid_of_isEnd h]
  | m :: z :: rest, a, h => by
    simp only [ropeShape.go, Bool.and_eq_true] at h
    have ih := strands_length_go (z :: rest) m h.2
    simp only [strands, List.length_cons] at ih ⊢
    rw [ih, List.filter_cons_of_pos h.1]
    simp

/-- A well-shaped rope has one more strand than it has sheaves and redirects. -/
theorem strands_length {rope : List Tok} (h : ropeShape rope = true) :
    (strands rope).length = (rope.filter Tok.isMid).length + 1 := by
  cases rope with
  | nil => simp [ropeShape] at h
  | cons a rest =>
    simp only [ropeShape, Bool.and_eq_true] at h
    rw [strands_length_go rest a h.2, List.filter_cons_of_neg (by simp [Tok.not_isMid_of_isEnd h.1])]

/-! ### Each strand vector is an edge vector -/

/-- Entries `0`, `1` or `-1`, with at most one `1` and at most one `-1`. -/
def IsEdge {α : Type} (w : α → Int) : Prop :=
  (∀ x, w x = 0 ∨ w x = 1 ∨ w x = -1)
    ∧ (∀ x y, w x = 1 → w y = 1 → x = y)
    ∧ (∀ x y, w x = -1 → w y = -1 → x = y)

/-- Direction of pull of a force-bearing token. -/
def Tok.dir? : Tok → Option Bool
  | .tie _ up => some up
  | .over _ up => some up
  | _ => none

/-- Neighbouring force-bearing tokens pull in opposite directions. `p` is the
direction of the token before the list, if that token bears force. -/
def altFrom : Option Bool → List Tok → Prop
  | _, [] => True
  | p, t :: rest => (∀ u u', p = some u → t.dir? = some u' → u ≠ u') ∧ altFrom t.dir? rest

theorem isEdge_pair (a b : Tok) (h : ∀ u u', a.dir? = some u → b.dir? = some u' → u ≠ u') :
    IsEdge (fun x => a.half x + b.half x) := by
  cases a <;> cases b <;> simp only [Tok.dir?] at h <;> simp only [IsEdge, Tok.half] <;>
    first
      | (refine ⟨fun x => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_⟩ <;> grind)

theorem isEdge_strands : ∀ (rope : List Tok) (p : Option Bool), altFrom p rope →
    ∀ w ∈ strands rope, IsEdge w
  | [], _, _ => by simp [strands]
  | [_], _, _ => by simp [strands]
  | a :: b :: rest, p, h => by
    simp only [altFrom] at h
    intro w hw
    simp only [strands, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact isEdge_pair a b h.2.1
    · exact isEdge_strands (b :: rest) a.dir? (by simp only [altFrom]; exact h.2) w hw

/-- What the scan remembers about the last token: after a force-bearing token
it holds that token's direction and has counted no redirect since. -/
def ScanInv (s : Scan) (p : Option Bool) : Prop :=
  ∀ u, p = some u → s.flips = 0 ∧ ∃ n, s.prev = some (n, u)

theorem Scan.contact_ok {v : Variant} {s : Scan} {n : Node} {up : Bool}
    (h : (s.contact v n up).ok = true) : s.ok = true := by
  unfold Scan.contact at h
  cases hp : s.prev <;> simp [hp] at h <;> simp [h]

theorem Scan.step_ok {v : Variant} {s : Scan} {t : Tok} (h : (s.step v t).ok = true) :
    s.ok = true := by
  cases t with
  | tie n up => exact Scan.contact_ok h
  | over n up => exact Scan.contact_ok h
  | anchor =>
    simp only [Scan.step] at h
    split at h <;> simp_all
  | hand => simp only [Scan.step] at h; simp_all
  | redirect => simpa [Scan.step] using h

theorem Scan.foldl_ok {v : Variant} : ∀ (rope : List Tok) (s : Scan),
    (rope.foldl (Scan.step v) s).ok = true → s.ok = true
  | [], _, h => h
  | t :: rest, s, h => Scan.step_ok (Scan.foldl_ok rest (s.step v t) h)

theorem scanInv_contact (v : Variant) (s : Scan) (n : Node) (up : Bool) :
    ScanInv (s.contact v n up) (some up) := by
  intro u hu
  cases hu
  unfold Scan.contact
  cases hp : s.prev <;> simp

theorem scanInv_step (v : Variant) (s : Scan) (t : Tok) : ScanInv (s.step v t) t.dir? := by
  cases t with
  | tie n up => exact scanInv_contact v s n up
  | over n up => exact scanInv_contact v s n up
  | anchor => intro u hu; simp [Tok.dir?] at hu
  | hand => intro u hu; simp [Tok.dir?] at hu
  | redirect => intro u hu; simp [Tok.dir?] at hu

theorem alt_contact {v : Variant} {s : Scan} {p : Option Bool} (hI : ScanInv s p) {n : Node}
    {up : Bool} (hok : (s.contact v n up).ok = true) : ∀ u, p = some u → u ≠ up := by
  intro u hu
  obtain ⟨hf, m, hm⟩ := hI u hu
  unfold Scan.contact at hok
  simp [hm, hf] at hok
  intro hEq
  simp [hEq] at hok

theorem alt_step {v : Variant} {s : Scan} {p : Option Bool} (hI : ScanInv s p) {t : Tok}
    (hok : (s.step v t).ok = true) : ∀ u u', p = some u → t.dir? = some u' → u ≠ u' := by
  intro u u' hu hu'
  cases t with
  | tie n up => simp only [Tok.dir?, Option.some.injEq] at hu'; subst hu'; exact alt_contact hI hok u hu
  | over n up => simp only [Tok.dir?, Option.some.injEq] at hu'; subst hu'; exact alt_contact hI hok u hu
  | anchor => simp [Tok.dir?] at hu'
  | hand => simp [Tok.dir?] at hu'
  | redirect => simp [Tok.dir?] at hu'

theorem altFrom_of_foldl {v : Variant} : ∀ (rope : List Tok) (s : Scan) (p : Option Bool),
    ScanInv s p → (rope.foldl (Scan.step v) s).ok = true → altFrom p rope
  | [], _, _, _, _ => trivial
  | t :: rest, s, p, hI, hok => by
    have hstep : (s.step v t).ok = true := Scan.foldl_ok rest _ hok
    exact ⟨alt_step hI hstep, altFrom_of_foldl rest (s.step v t) t.dir? (scanInv_step v s t) hok⟩

/-- If a rope passes the direction rules, each of its strand vectors is an edge vector. -/
theorem isEdge_of_scan {v : Variant} {rope : List Tok} (h : (scan v rope).ok = true) :
    ∀ w ∈ strands rope, IsEdge w := by
  refine isEdge_strands rope none (altFrom_of_foldl rope Scan.init none ?_ h)
  intro u hu
  cases hu

/-! ### Counting sheaves -/

theorem FullRig.count_acc (p : Tok → Bool) : ∀ (ropes : List (List Tok)) (acc : Nat),
    ropes.foldl (fun acc rope => acc + (rope.filter p).length) acc
      = acc + (ropes.flatten.filter p).length
  | [], acc => by simp
  | rope :: ropes, acc => by
    simp only [List.foldl_cons, List.flatten_cons, List.filter_append, List.length_append]
    rw [FullRig.count_acc p ropes]
    omega

theorem FullRig.count_eq (r : FullRig) (p : Tok → Bool) :
    r.count p = (r.ropes.flatten.filter p).length := by
  simp [FullRig.count, FullRig.count_acc]

/-- Index of the floating pulley whose sheave the token runs over. -/
def Tok.overIdx? : Tok → Option Nat
  | .over (.floating j) _ => some j
  | _ => none

/-- The token is a pulley on the load or a redirect. -/
def Tok.isFixedPulley : Tok → Bool
  | .over .load _ => true
  | .redirect => true
  | _ => false

theorem filterMap_overIdx_cons (t : Tok) (T : List Tok) :
    (t :: T).filterMap Tok.overIdx?
      = match t.overIdx? with
        | some j => j :: T.filterMap Tok.overIdx?
        | none => T.filterMap Tok.overIdx? := by
  cases h : t.overIdx? <;> simp [h]

theorem length_filter_isMid (T : List Tok) :
    (T.filter Tok.isMid).length
      = (T.filterMap Tok.overIdx?).length + (T.filter Tok.isFixedPulley).length := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [filterMap_overIdx_cons]
    cases t with
    | over n up =>
      cases n <;> simp [List.filter_cons, Tok.isMid, Tok.overIdx?, Tok.isFixedPulley, ih] <;> omega
    | redirect => simp [List.filter_cons, Tok.isMid, Tok.overIdx?, Tok.isFixedPulley, ih]; omega
    | anchor => simp [Tok.isMid, Tok.overIdx?, Tok.isFixedPulley, ih]
    | hand => simp [Tok.isMid, Tok.overIdx?, Tok.isFixedPulley, ih]
    | tie n up => simp [Tok.isMid, Tok.overIdx?, Tok.isFixedPulley, ih]

theorem length_split (F : Nat) : ∀ (J : List Nat), (∀ j ∈ J, j < F + 1) →
    J.length = (J.filter (fun j => decide (j < F))).length + J.count F
  | [], _ => by simp
  | j :: J, h => by
    have ih := length_split F J (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have hj := h j (List.mem_cons_self ..)
    by_cases hlt : j < F
    · have hne : j ≠ F := by omega
      simp [hlt, hne, ih]
      omega
    · have heq : j = F := by omega
      subst heq
      simp [ih]
      omega

/-- A list of numbers below `F` in which no number occurs twice has at most `F` entries. -/
theorem length_le_of_count_le_one : ∀ (F : Nat) (J : List Nat), (∀ j ∈ J, j < F) →
    (∀ i, i < F → J.count i ≤ 1) → J.length ≤ F
  | 0, J, h, _ => by
    cases J with
    | nil => simp
    | cons j J => exact absurd (h j (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | F + 1, J, h, hc => by
    rw [length_split F J h]
    have h1 := hc F (Nat.lt_succ_self F)
    have h2 : (J.filter (fun j => decide (j < F))).length ≤ F := by
      apply length_le_of_count_le_one F
      · intro j hj
        simpa using (List.mem_filter.mp hj).2
      · intro i hi
        exact Nat.le_trans (List.filter_sublist.count_le i) (hc i (Nat.lt_succ_of_lt hi))
    omega

theorem count_overIdx (i : Nat) (T : List Tok) :
    (T.filterMap Tok.overIdx?).count i
      = (T.filter (fun t =>
          match t with
          | .over (.floating j) _ => j == i
          | _ => false)).length := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [filterMap_overIdx_cons]
    cases t with
    | over n up =>
      cases n with
      | load => simp [Tok.overIdx?, ih]
      | floating j =>
        by_cases h : j = i <;> simp [Tok.overIdx?, h, ih]
    | redirect => simp [Tok.overIdx?, ih]
    | anchor => simp [Tok.overIdx?, ih]
    | hand => simp [Tok.overIdx?, ih]
    | tie n up => simp [Tok.overIdx?, ih]

/-- Total number of sheaves and redirects on the ropes of a rig. -/
def FullRig.mids (r : FullRig) : Nat :=
  (r.ropes.map (fun rope => (rope.filter Tok.isMid).length)).sum

theorem mids_eq_flatten : ∀ (ropes : List (List Tok)),
    (ropes.map (fun rope => (rope.filter Tok.isMid).length)).sum
      = (ropes.flatten.filter Tok.isMid).length
  | [] => by simp
  | rope :: ropes => by
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.filter_append,
      List.length_append, mids_eq_flatten ropes]

/-- The sheaves of all ropes together number at most the pulleys of the rig. -/
theorem mids_le_pulleys {r : FullRig} (h : r.sheavesOK = true) : r.mids ≤ r.pulleys := by
  simp only [FullRig.sheavesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    FullRig.count_eq] at h
  obtain ⟨hone, hbad⟩ := h
  have hJ : (r.ropes.flatten.filterMap Tok.overIdx?).length ≤ r.floating := by
    apply length_le_of_count_le_one
    · intro j hj
      obtain ⟨t, ht, htj⟩ := List.mem_filterMap.mp hj
      have hall := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hbad) t ht
      cases t with
      | over n up =>
        cases n with
        | load => simp [Tok.overIdx?] at htj
        | floating k =>
          simp only [Tok.overIdx?, Option.some.injEq] at htj
          subst htj
          simpa using hall
      | redirect => simp [Tok.overIdx?] at htj
      | anchor => simp [Tok.overIdx?] at htj
      | hand => simp [Tok.overIdx?] at htj
      | tie n up => simp [Tok.overIdx?] at htj
    · intro i hi
      rw [count_overIdx]
      exact Nat.le_of_eq (hone i hi)
  have hp : r.pulleys = r.floating + (r.ropes.flatten.filter Tok.isFixedPulley).length := by
    simp only [FullRig.pulleys, FullRig.count_eq]
    congr 2
  rw [FullRig.mids, mids_eq_flatten, length_filter_isMid, hp]
  omega

/-! ### What a certificate says, in terms of strands -/

theorem foldl_add_eq_sum {α : Type} (g : α → Int) : ∀ (l : List α) (a : Int),
    l.foldl (fun acc p => acc + g p) a = a + (l.map g).sum
  | [], a => by simp
  | p :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_add_eq_sum g l]
    omega

/-- The net force on a node is the sum over the ropes of tension times strand sum. -/
theorem netForce_toRig {r : FullRig} (hshape : ∀ rope ∈ r.ropes, ropeShape rope = true)
    (ts : List Int) (x : Node) :
    netForce r.toRig ts x = ((r.ropes.zip ts).map (fun p => p.2 * strandSum p.1 x)).sum := by
  simp only [netForce, FullRig.toRig, foldl_add_eq_sum, Int.zero_add, List.zip_map_left,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact ropeForce_eq_strands (hshape p.1 (List.of_mem_zip hp).1) p.2 x

/-- The entries of the matrix whose determinant the checker computes. -/
theorem ropeForce_getD {r : FullRig} (hshape : ∀ rope ∈ r.ropes, ropeShape rope = true)
    (k : Nat) (x : Node) :
    ropeForce (r.toRig.ropes.getD k []) 1 x = strandSum (r.ropes.getD k []) x := by
  simp only [FullRig.toRig]
  by_cases hk : k < r.ropes.length
  · have h1 : (r.ropes.map (fun rope => rope.filterMap Tok.contact?)).getD k []
        = (r.ropes.getD k []).filterMap Tok.contact? := by
      simp [List.getD_eq_getElem?_getD, hk]
    have hmem : r.ropes.getD k [] ∈ r.ropes := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [h1, ropeForce_eq_strands (hshape _ hmem)]
    omega
  · have h1 : (r.ropes.map (fun rope => rope.filterMap Tok.contact?)).getD k [] = [] := by
      simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hk]
    have h2 : r.ropes.getD k [] = [] := by
      simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hk]
    rw [h1, h2]
    simp [ropeForce, strandSum, strands]

/-- Everything the bound uses from a certificate. -/
structure CertFacts (v : Variant) (r : FullRig) (n : Nat) (ts : List Int) (num den : Nat) :
    Prop where
  ropes_length : r.ropes.length = r.floating + 1
  ts_length : ts.length = r.floating + 1
  ts_pos : ∀ t ∈ ts, 0 < t
  shape : ∀ rope ∈ r.ropes, ropeShape rope = true
  scan_ok : ∀ rope ∈ r.ropes, (scan v rope).ok = true
  mids_le : r.mids ≤ n
  balance : ∀ i, i < r.floating →
    ((r.ropes.zip ts).map (fun p => p.2 * strandSum p.1 (.floating i))).sum = 0
  det_ne : detAux r.floating (fun i k => strandSum (r.ropes.getD (k + 1) []) (.floating i)) ≠ 0
  num_pos : 0 < num
  den_pos : 0 < den
  ratio : (((r.ropes.zip ts).map (fun p => p.2 * strandSum p.1 .load)).sum).natAbs * den
    = num * (ts.headD 0).natAbs

theorem certFacts {v : Variant} {r : FullRig} {n : Nat} {ts : List Int} {hs : List Nat}
    {num den : Nat} (h : certifies v r n ts hs num den = true) : CertFacts v r n ts num den := by
  simp only [certifies, structureOK, forcesOK, ratioOK, balanced, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hp, ⟨⟨⟨⟨⟨⟨hlen, hshape⟩, _⟩, hsheaves⟩, hscan⟩, _⟩, _⟩⟩, ⟨⟨⟨htl, htpos⟩, hbal⟩, hdet⟩⟩,
    ⟨⟨⟨hnum, hden⟩, hratio⟩, _⟩⟩ := h
  have hrl : r.toRig.ropes.length = r.ropes.length := by simp [FullRig.toRig]
  refine
    { ropes_length := hlen
      ts_length := by rw [htl, hrl, hlen]
      ts_pos := htpos
      shape := hshape
      scan_ok := hscan
      mids_le := Nat.le_trans (mids_le_pulleys hsheaves) hp
      balance := ?_
      det_ne := ?_
      num_pos := hnum
      den_pos := hden
      ratio := ?_ }
  · intro i hi
    rw [← netForce_toRig hshape]
    exact hbal i hi
  · have hfun : (fun i k => ropeForce (r.toRig.ropes.getD (k + 1) []) 1 (Node.floating i))
        = (fun i k => strandSum (r.ropes.getD (k + 1) []) (Node.floating i)) := by
      funext i k
      exact ropeForce_getD hshape (k + 1) (Node.floating i)
    rw [← hfun]
    exact hdet
  · rw [← netForce_toRig hshape]
    exact hratio

end PulleyNumbers
