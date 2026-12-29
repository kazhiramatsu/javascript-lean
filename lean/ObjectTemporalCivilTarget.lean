import ObjectTemporalCivilSpan

/-!
The year change preserves a code, possibly replacing an absent leap
month under constrain. The subsequent month change uses ordinals.
Only the final month supplies the bound on the input day.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Shift
open CalendarYear CalendarMonth Balance

structure Target where
  plan : Year
  code : Code
  month : Nat
  slot : Slot
  width : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def sourceCode (v : DateValue) := v.calendarYear.code v.place.month

def target (s : System) (v : DateValue) (d : Amount) : Option Target := do
  let y := v.place.year + d.years
  let z ← s.plan y
  let code ← z.choose s (sourceCode v)
  let m ← z.ordinal code
  let t ← move s .months 130 y (↑m - 1 + d.months)
  let w ← CalendarMonth.width t.plan.widths t.index.toNat
  guard (decide (0 < w))
  return ⟨z,code,m,t,w⟩

structure Chosen (s : System) (v : DateValue) (d : Amount) (x : Target) : Prop where
  year : s.plan (v.place.year + d.years) = some x.plan
  choice : x.plan.choose s (sourceCode v) = some x.code
  ordinal : x.plan.ordinal x.code = some x.month
  crossed : Moved s .months (v.place.year + d.years) (↑x.month - 1 + d.months) x.slot
  measured : CalendarMonth.width x.slot.plan.widths x.slot.index.toNat = some x.width
  nonempty : 0 < x.width

variable {s : System} {v : DateValue} {d : Amount} {x : Target}

theorem chosen (ok : target s v d = some x) : Chosen s v d x := by
  unfold target at ok
  obtain ⟨_,year,ok⟩ := unpack ok
  obtain ⟨_,choice,ok⟩ := unpack ok
  obtain ⟨_,ordinal,ok⟩ := unpack ok
  obtain ⟨_,crossed,ok⟩ := unpack ok
  obtain ⟨_,measured,ok⟩ := unpack ok
  obtain ⟨_,ne,ok⟩ := unpack ok
  cases ok
  exact ⟨year,choice,ordinal,moved crossed,measured,of_decide_eq_true (requireTrue ne)⟩

theorem Chosen.missing (h : Chosen s v d x) (diff : sourceCode v ≠ x.code) :
    x.plan.ordinal (sourceCode v) = none ∧ s.common (sourceCode v) = some x.code := by
  have step := h.choice
  unfold Year.choose at step
  cases e : x.plan.ordinal (sourceCode v) with
  | none => rw [e] at step; exact ⟨rfl,step⟩
  | some m =>
    rw [e] at step
    exact False.elim (diff (Option.some.inj step))

def Target.excess (v : DateValue) (x : Target) :=
  decide (sourceCode v ≠ x.code ∨ x.width < v.place.day)

def Target.day (v : DateValue) (x : Target) := min v.place.day x.width

theorem Chosen.reason (h : Chosen s v d x) (bad : x.excess v) :
    (x.plan.ordinal (sourceCode v) = none ∧ s.common (sourceCode v) = some x.code) ∨
      x.width < v.place.day := by
  rcases of_decide_eq_true bad with diff|late
  · exact .inl (h.missing diff)
  · exact .inr late

theorem Target.unaltered (ok : x.excess v = false) :
    sourceCode v = x.code ∧ x.day v = v.place.day := by
  have no : ¬ (sourceCode v ≠ x.code ∨ x.width < v.place.day) := of_decide_eq_false ok
  have same : sourceCode v = x.code := by
    by_cases eq : sourceCode v = x.code
    · exact eq
    · exact False.elim (no (Or.inl eq))
  exact ⟨same,Nat.min_eq_left (Nat.le_of_not_lt fun lt => no (Or.inr lt))⟩

end JsProof.Objects.Temporal.Civil.Shift
