import ObjectTemporalCivilResolve

/-!
Partial error semantics for CalendarResolveFields on date and
year-month bags. A missing field has priority over conflicting
calendar values. Neither an unknown calendar year nor an unsupported
conversion is evidence for an exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.Civil.Fault

inductive Class where
  | missing | invalid
  deriving Repr, DecidableEq, Lean.ToExpr

def clash (f : Fields) (z : Year) : Bool :=
  match f.monthCode, f.month with
  | some c, some n =>
    match z.ordinal c with
    | some m => decide (m ≠ n)
    | none => false
  | _,_ => false

theorem disagree {f z} (h : clash f z) :
    ∃ c m n, f.monthCode = some c ∧ f.month = some n ∧ z.ordinal c = some m ∧
      z.code m = c ∧ m ≠ n := by
  unfold clash at h
  split at h
  · next c n hc hn =>
    split at h
    · next m hm =>
      exact ⟨c,m,n,hc,hn,hm,(code_of_ordinal hm).2.2,of_decide_eq_true h⟩
    · contradiction
  · contradiction

def outside (f : Fields) (k : CalendarYear.Kind) (z : Year) : Bool :=
  match f.resolveMonth z, f.resolveDay k with
  | some m, some d => !(Place.mk 0 m d).fits z
  | _,_ => false

/-- An invalid ordinal or day is certified only under reject overflow. -/
inductive Conflict (f : Fields) (k : CalendarYear.Kind) (z : Year) (reject : Bool) : Prop where
  | mismatch {c m n}
      (code : f.monthCode = some c) (number : f.month = some n)
      (ordinal : z.ordinal c = some m) (inverse : z.code m = c)
      (different : m ≠ n) : Conflict f k z reject
  | bounds {m d} (strict : reject = true)
      (month : f.resolveMonth z = some m) (day : f.resolveDay k = some d)
      (bad : ∀ y, (Place.mk y m d).fits z = false) : Conflict f k z reject

def invalid (f : Fields) (k : CalendarYear.Kind) (z : Year) (reject : Bool) :=
  clash f z || (reject && outside f k z)

theorem conflict {f k z reject} (h : invalid f k z reject) : Conflict f k z reject := by
  have cases_of_or {a b : Bool} (both : a || b) : a = true ∨ b = true := by
    cases a with
    | true => exact .inl rfl
    | false => exact .inr both
  obtain yes | yes := cases_of_or h
  · obtain ⟨_,_,_,hc,hn,hm,back,ne⟩ := disagree yes
    exact .mismatch hc hn hm back ne
  · obtain ⟨strict,hit⟩ := Bool.and_eq_true_iff.mp yes
    unfold outside at hit
    split at hit
    · next m d hm hd =>
      exact .bounds strict hm hd fun _ => Bool.not_eq_true' _ |>.mp hit
    · contradiction

def diagnose (s : Civil.System) (k : CalendarYear.Kind) (f : Fields) (reject : Bool) :
    Option Class := do
  if f.incomplete s.eras k then return .missing
  let y ← f.resolveYear s.eras
  let z ← s.plan y
  guard (invalid f k z reject)
  return .invalid

inductive Fails (s : Civil.System) (k : CalendarYear.Kind) (f : Fields) (reject : Bool) : Class → Prop where
  | insufficient (missing : f.incomplete s.eras k = true) : Fails s k f reject .missing
  | inconsistent {y z}
      (complete : f.incomplete s.eras k = false)
      (year : f.resolveYear s.eras = some y) (provider : s.plan y = some z)
      (bad : Conflict f k z reject) : Fails s k f reject .invalid

theorem classified {s k f reject c} (ok : diagnose s k f reject = some c) :
    Fails s k f reject c := by
  unfold diagnose at ok
  split at ok
  · next absent =>
    cases ok
    exact .insufficient absent
  · next present =>
    cases year : f.resolveYear s.eras with
    | none => rw [year] at ok; contradiction
    | some y =>
      rw [year] at ok
      change (s.plan y >>= fun z => guard (invalid f k z reject) >>= fun _ =>
        some Class.invalid) = some c at ok
      cases plan : s.plan y with
      | none => rw [plan] at ok; contradiction
      | some z =>
        rw [plan] at ok
        change (guard (invalid f k z reject) >>= fun _ => some Class.invalid) = some c at ok
        cases inv : invalid f k z reject with
        | false => rw [inv] at ok; contradiction
        | true =>
          rw [inv] at ok
          cases ok
          exact .inconsistent (Bool.eq_false_iff.mpr present) year plan (conflict inv)

theorem priority {s : Civil.System} {k f} (missing : Fields.incomplete f s.eras k)
    (reject : Bool) : diagnose s k f reject = some .missing := by
  unfold diagnose
  rw [ite_eq_left missing]
  rfl

theorem Fails.unique {s k f reject a b} (x : Fails s k f reject a) (y : Fails s k f reject b) :
    a = b := by
  cases x with
  | insufficient missing =>
    cases y with
    | insufficient => rfl
    | inconsistent complete => rw [complete] at missing; contradiction
  | inconsistent complete =>
    cases y with
    | insufficient missing => rw [complete] at missing; contradiction
    | inconsistent => rfl

end JsProof.Objects.Temporal.Civil.Fault
