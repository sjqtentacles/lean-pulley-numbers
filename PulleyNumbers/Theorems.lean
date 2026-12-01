import PulleyNumbers.Model

/-!
# General statements

Unlike the files in `Data/`, nothing here is about one particular rig. These
are the first theorems that hold for every rig.
-/

namespace PulleyNumbers

/-- A rig that fits a budget of `n` pulleys fits any larger budget. -/
theorem certifies_mono {v : Variant} {r : FullRig} {n m : Nat} {ts : List Int} {hs : List Nat}
    {num den : Nat} (h : certifies v r n ts hs num den = true) (hnm : n ≤ m) :
    certifies v r m ts hs num den = true := by
  simp only [certifies, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨Nat.le_trans h.1.1.1 hnm, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- More pulleys never lose a ratio: the achievable sets are nested. -/
theorem Achievable.mono {v : Variant} {n m num den : Nat} (h : Achievable v n num den)
    (hnm : n ≤ m) : Achievable v m num den := by
  obtain ⟨r, ts, hs, hc⟩ := h
  exact ⟨r, ts, hs, certifies_mono hc hnm⟩

/-- The ratio is a fraction: `num / den` and `(k * num) / (k * den)` are the same claim. -/
theorem Achievable.scale {v : Variant} {n num den : Nat} (h : Achievable v n num den)
    {k : Nat} (hk : 0 < k) : Achievable v n (k * num) (k * den) := by
  obtain ⟨r, ts, hs, hc⟩ := h
  refine ⟨r, ts, hs, ?_⟩
  simp only [certifies, ratioOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc ⊢
  obtain ⟨hrest, ⟨⟨hnum, hden⟩, heq⟩, hdir⟩ := hc
  refine ⟨hrest, ⟨⟨Nat.mul_pos hk hnum, Nat.mul_pos hk hden⟩, ?_⟩, hdir⟩
  rw [Nat.mul_left_comm, heq, Nat.mul_assoc]

/-! ### Every practical rig is a general rig -/

/-- Two scan states that agree, except that the second may be `ok` when the first is not. -/
structure ScanLe (s s' : Scan) : Prop where
  ok : s.ok = true → s'.ok = true
  first : s.first = s'.first
  afterAnchor : s.afterAnchor = s'.afterAnchor
  prev : s.prev = s'.prev
  flips : s.flips = s'.flips
  edges : s.edges = s'.edges

theorem ScanLe.contact {s s' : Scan} (h : ScanLe s s') (n : Node) (up : Bool) :
    ScanLe (s.contact .practical n up) (s'.contact .general n up) := by
  obtain ⟨ok, first, afterAnchor, prev, flips, edges⟩ := s
  obtain ⟨ok', first', afterAnchor', prev', flips', edges'⟩ := s'
  obtain ⟨hok, hfirst, hafter, hprev, hflips, hedges⟩ := h
  simp only at hok hfirst hafter hprev hflips hedges
  subst hfirst hafter hprev hflips hedges
  cases prev with
  | none =>
    constructor <;> simp_all [Scan.contact]
  | some p =>
    obtain ⟨m, upm⟩ := p
    constructor <;> simp_all [Scan.contact]

theorem ScanLe.step {s s' : Scan} (h : ScanLe s s') (t : Tok) :
    ScanLe (s.step .practical t) (s'.step .general t) := by
  cases t with
  | tie n up => exact h.contact n up
  | over n up => exact h.contact n up
  | anchor =>
    obtain ⟨ok, first, afterAnchor, prev, flips, edges⟩ := s
    obtain ⟨ok', first', afterAnchor', prev', flips', edges'⟩ := s'
    obtain ⟨hok, hfirst, hafter, hprev, hflips, hedges⟩ := h
    simp only at hok hfirst hafter hprev hflips hedges
    subst hfirst hafter hprev hflips hedges
    cases first <;> constructor <;> simp_all [Scan.step]
  | hand =>
    obtain ⟨hok, hfirst, hafter, hprev, hflips, hedges⟩ := h
    constructor <;> simp_all [Scan.step]
  | redirect =>
    obtain ⟨hok, hfirst, hafter, hprev, hflips, hedges⟩ := h
    constructor <;> simp_all [Scan.step]

theorem ScanLe.foldl (rope : List Tok) {s s' : Scan} (h : ScanLe s s') :
    ScanLe (rope.foldl (Scan.step .practical) s) (rope.foldl (Scan.step .general) s') := by
  induction rope generalizing s s' with
  | nil => exact h
  | cons t rest ih => exact ih (h.step t)

theorem scan_practical_le (rope : List Tok) : ScanLe (scan .practical rope) (scan .general rope) :=
  ScanLe.foldl rope ⟨id, rfl, rfl, rfl, rfl, rfl⟩

/-- The practical rules are restrictions of the general ones. -/
theorem structureOK_general_of_practical {r : FullRig} {hs : List Nat}
    (h : structureOK .practical r hs = true) : structureOK .general r hs = true := by
  have hE : ∀ rope, (scan .practical rope).edges = (scan .general rope).edges :=
    fun rope => (scan_practical_le rope).edges
  simp only [structureOK, Bool.and_eq_true, hE] at h ⊢
  obtain ⟨⟨⟨hpre, hok⟩, hlen⟩, hheights⟩ := h
  refine ⟨⟨⟨hpre, ?_⟩, hlen⟩, hheights⟩
  rw [List.all_eq_true] at hok ⊢
  exact fun rope hmem => (scan_practical_le rope).ok (hok rope hmem)

theorem certifies_general_of_practical {r : FullRig} {n : Nat} {ts : List Int} {hs : List Nat}
    {num den : Nat} (h : certifies .practical r n ts hs num den = true) :
    certifies .general r n ts hs num den = true := by
  simp only [certifies, ratioOK, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨hp, hs'⟩, hf⟩, ⟨hr, _⟩⟩ := h
  exact ⟨⟨⟨hp, structureOK_general_of_practical hs'⟩, hf⟩, ⟨hr, by simp⟩⟩

/-- Anything a practical rig can do, a general rig can do with the same pulleys. -/
theorem Achievable.general_of_practical {n num den : Nat} (h : Achievable .practical n num den) :
    Achievable .general n num den := by
  obtain ⟨r, ts, hs, hc⟩ := h
  exact ⟨r, ts, hs, certifies_general_of_practical hc⟩

end PulleyNumbers
