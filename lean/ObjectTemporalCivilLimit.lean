import ObjectTemporalCivilResolve

/-!
ConstrainMonthCode followed by the day bound for a change to one of
year, monthCode or day. The starting calendar value supplies the
other fields. A calendar with no provider data cannot certify either
a normal result or an exception. Both policies consult the same year.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.Civil


inductive Update where
  | year (y : Int)
  | code (c : Code)
  | day (d : Nat)
  deriving Lean.ToExpr, Repr

def Update.fields : Update → Fields
  | .year y => {year := some y}
  | .code c => {monthCode := some c}
  | .day n => {day := some n}

def Update.merged (u : Update) (v : DateValue) (s : System) (k : CalendarYear.Kind) :=
  (v.fields k).merge s.eras (u.fields.prepare s.eras k)

/-- An absent leap month can be replaced only for a calendar admitting
that code. Hebrew Adar I moves forward to Adar. Chinese and Dangi use
the preceding ordinary month with the same month number. -/
def System.common (s : System) (c : Code) : Option Code :=
  match s with
  | .chinese | .dangi =>
    if c.leap ∧ 1 ≤ c.number ∧ c.number ≤ 12 then some ⟨c.number,false⟩ else none
  | .hebrew => if c = ⟨5,true⟩ then some ⟨6,false⟩ else none
  | _ => none

def Year.choose (z : Year) (s : System) (c : Code) : Option Code :=
  if (z.ordinal c).isSome then some c else s.common c

structure Selection where
  year : Int
  plan : Year
  requested : Code
  chosen : Code
  ordinal : Nat
  day : Nat
  width : Nat
  deriving Repr

def Fields.select (f : Fields) (s : System) (k : CalendarYear.Kind) : Option Selection := do
  let y ← f.resolveYear s.eras
  let z ← s.plan y
  let code ← f.monthCode
  let used ← z.choose s code
  let month ← z.ordinal used
  let day ← f.resolveDay k
  let width ← CalendarMonth.width z.widths (month - 1)
  return ⟨y,z,code,used,month,day,width⟩

abbrev Selection.excess (x : Selection) :=
  x.requested ≠ x.chosen ∨ x.width < x.day

def Selection.overflows (x : Selection) :=
  decide (x.requested ≠ x.chosen ∨ x.width < x.day)

def Selection.adjust (x : Selection) (f : Fields) (k : CalendarYear.Kind) : Fields :=
  { f with monthCode := some x.chosen
           day := if k = .yearMonth then none else some (min x.day x.width) }

structure Selected (f : Fields) (s : System) (k : CalendarYear.Kind) (x : Selection) : Prop where
  year : f.resolveYear s.eras = some x.year
  provider : s.plan x.year = some x.plan
  requested : f.monthCode = some x.requested
  code : x.plan.choose s x.requested = some x.chosen
  ordinal : x.plan.ordinal x.chosen = some x.ordinal
  day : f.resolveDay k = some x.day
  width : CalendarMonth.width x.plan.widths (x.ordinal - 1) = some x.width

private theorem extract {x : Option α} {cont : α → Option β} {v : β}
    (h : (x >>= cont) = some v) : ∃ t, x = some t ∧ cont t = some v := by
  cases x with
  | none => contradiction
  | some t => exact ⟨t,rfl,h⟩

theorem selected {f : Fields} {s : System} {k : CalendarYear.Kind} {x : Selection}
    (hit : f.select s k = some x) : Selected f s k x := by
  unfold Fields.select at hit
  obtain ⟨_,year,h⟩ := extract hit
  obtain ⟨_,plan,h⟩ := extract h
  obtain ⟨_,code,h⟩ := extract h
  obtain ⟨_,chosen,h⟩ := extract h
  obtain ⟨_,month,h⟩ := extract h
  obtain ⟨_,day,h⟩ := extract h
  obtain ⟨_,width,h⟩ := extract h
  cases h
  exact ⟨year,plan,code,chosen,month,day,width⟩

theorem Selected.missing {f : Fields} {s : System} {k : CalendarYear.Kind} {x : Selection}
    (h : Selected f s k x) (diff : x.requested ≠ x.chosen) :
    x.plan.ordinal x.requested = none ∧ s.common x.requested = some x.chosen := by
  have pick := h.code
  unfold Year.choose at pick
  cases hp : x.plan.ordinal x.requested with
  | none => rw [hp] at pick; exact ⟨rfl,pick⟩
  | some i =>
    rw [hp] at pick
    exact False.elim (diff (Option.some.inj pick))

theorem Selection.tooLarge {x : Selection} (h : x.overflows) : x.excess :=
  of_decide_eq_true h

theorem Selection.inBounds {x : Selection} (h : x.overflows = false) :
    x.requested = x.chosen ∧ x.day ≤ x.width := by
  have fit := of_decide_eq_false h
  exact ⟨Decidable.byContradiction fun e => fit (Or.inl e),
    Nat.le_of_not_lt fun e => fit (Or.inr e)⟩

end JsProof.Objects.Temporal.Civil
