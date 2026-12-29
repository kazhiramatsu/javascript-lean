import Test262NumericPrefix

/-!
Strict inequality is not the harness's SameValue test. Each unequal
comparison would enter a throwing branch which repeats the first call.
A successful derivation records the calls in evaluation order and proves
that every such branch is skipped, including its argument evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericGuards
open JsProof.Values JsProof.Objects
open NumericPrefix (Call Probe Policy Expected Invoked)

abbrev Tokens := NumericPrefix.Tokens

structure Program where
  guards : List Probe
  last : Option Probe
  deriving Repr,DecidableEq,Lean.ToExpr

def calls (q : Probe) : List Call :=
  q.actual :: match q.expected with
    | .number _ => []
    | .call c => [c]

def itinerary : List Probe → Option Probe → List Call
  | [],none => []
  | [],some q => calls q
  | q::qs,tail => calls q ++ itinerary qs tail

def Strict (x y : Number) :=
  x ≠ .nan ∧ y ≠ .nan ∧
  (x = y ∨ (x = .posZero ∧ y = .negZero) ∨ (x = .negZero ∧ y = .posZero))

def Skips (p : Policy) (q : Probe) : Prop :=
  ∃ x y, q.actual.Effect p x ∧ q.expected.Effect p y ∧ Strict x y

def Passes (p : Policy) (q : Probe) : Bool :=
  match q.actual.eval p, q.expected.eval p with
  | some x,some y => x.strictEqual y
  | _,_ => false

theorem skips_iff : Passes p q = true ↔ Skips p q := by
  constructor
  · intro good
    rw [Passes] at good
    split at good
    next x y l r =>
      exact ⟨x,y,Call.eval_iff.mp l,Expected.eval_iff.mp r,(Number.strictEqual_iff _ _).mp good⟩
    next => cases good
  · rintro ⟨x,y,l,r,ok⟩
    rw [Passes,Call.eval_iff.mpr l,Expected.eval_iff.mpr r]
    exact (Number.strictEqual_iff _ _).mpr ok

theorem Skips.every (ok : Skips NumericPrefix.reject q) (p : Policy) : Skips p q := by
  obtain ⟨x,y,l,r,ok⟩ := ok
  refine ⟨x,y,Invoked.every l p,?_,ok⟩
  cases eq : q.expected with
  | number _ => rw [eq] at r; exact r
  | call _ => rw [eq] at r; exact Invoked.every r p

theorem never_nan (ok : Skips p q) (hit : q.actual.eval p = some .nan) : False := by
  obtain ⟨_,_,l,_,no,_⟩ := ok
  exact no (Option.some.inj ((Call.eval_iff.mpr l).symm.trans hit))

-- A successful false branch has a nonempty undefined completion. A
-- possible last assertion uses SameValue instead of strict equality.
inductive Executes (p : Policy) : List Probe → Option Probe → List Call → Datum → Prop where
  | finish : Executes p [] none [] .undef
  | same : q.Effect p → Executes p [] (some q) (calls q) .undef
  | next : Skips p q → Executes p qs tail log .undef →
      Executes p (q::qs) tail (calls q ++ log) .undef

def check (p : Policy) (a : Program) :=
  decide (a.guards ≠ []) && a.guards.all (Passes p) &&
    match a.last with
    | none => true
    | some q => q.check p

theorem Executes.exact (run : Executes p rows tail events result) :
    events = itinerary rows tail ∧ result = .undef := by
  induction run with
  | finish => exact ⟨rfl,rfl⟩
  | same => exact ⟨rfl,rfl⟩
  | next _ _ ih => rw [itinerary,ih.1];exact ⟨rfl,rfl⟩

theorem Executes.every (run : Executes NumericPrefix.reject rows tail events result) (p : Policy) :
    Executes p rows tail events result := by
  induction run with
  | finish => exact .finish
  | same h => exact .same (Probe.every h p)
  | next h _ ih => exact .next (h.every p) ih

theorem executes_iff :
    (rows.all (Passes p) && (match tail with
      | none => true | some q => Probe.check p q)) = true ↔
    Executes p rows tail (itinerary rows tail) .undef := by
  induction rows with
  | nil =>
    cases tail with
    | none => exact ⟨fun _ => .finish,fun _ => rfl⟩
    | some q =>
      change q.check p = true ↔ _
      rw [Probe.checked]
      exact ⟨Executes.same,fun h => by cases h with | same ok => exact ok⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_assoc,Bool.and_eq_true,skips_iff,ih]
    constructor
    · exact fun h => .next h.1 h.2
    · intro ok
      generalize eq : itinerary (q :: qs) tail = steps at ok
      cases ok with
      | next h run => rw [← run.exact.1];exact ⟨h,run⟩

def approved (a : Program) := check NumericPrefix.reject a

def Correct (a : Program) :=
  a.guards ≠ [] ∧ ∀ p, Executes p a.guards a.last (itinerary a.guards a.last) .undef

theorem approved_iff : approved a = true ↔ Correct a := by
  rw [approved,check,Correct,Bool.and_assoc,Bool.and_eq_true,decide_eq_true_eq,executes_iff]
  exact and_congr Iff.rfl ⟨fun run p => run.every p,fun all => all NumericPrefix.reject⟩

end JsProof.Test262.NumericGuards
