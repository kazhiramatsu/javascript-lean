import ObjectTemporalObservedEarly

/-!
Both phases lead to RangeError. The full trace and reason identify
the failing operation even when the last independent conversion and a
cross-option check would otherwise have the same observable log.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Observed
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

inductive Cause where
  | option (key : Field)
  | combination (why : Reason)
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Rejection (k : Options.Kind) (f : Family) (b : Bag) :
    Plan → List Event → Cause → Prop where
  | option : schedule k f = some q → Early b q.reads events key →
      Rejection k f b q events (.option key)
  | combination : Late k f b q events err → Rejection k f b q events (.combination err)

def diagnose (k : Options.Kind) (f : Family) (b : Bag) : Option (Plan × List Event × Cause) := do
  let q ← schedule k f
  if let some (events,key) := early b q.reads then return (q,events,.option key)
  let log ← readAll b q.reads
  let err ← fault b (joint f b k) q.checks
  return (q,log,.combination err)

variable {k : Options.Kind} {f : Family} {b : Bag} {q : Plan} {events : List Event} {c : Cause}

theorem no_early {xs log} (r : Reads b xs log) : early b xs = none := by
  cases eq : early b xs with
  | none => rfl
  | some out =>
    obtain ⟨events,key⟩ := out
    have no := (early_iff.mp eq).incomplete
    rw [reads_iff.mpr r] at no
    cases no

theorem diagnose_iff : diagnose k f b = some (q,events,c) ↔ Rejection k f b q events c := by
  constructor
  · intro ok
    obtain ⟨a,plan,ok⟩ := Assign.bind_some_iff.mp ok
    cases hit : early b a.reads with
    | none =>
      rw [hit] at ok
      obtain ⟨log,get,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨err,failure,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact .combination ⟨plan,reads_iff.mp get,first_fault.mp failure⟩
    | some pair =>
      obtain ⟨_,_⟩ := pair
      rw [hit] at ok
      cases ok
      exact .option plan (early_iff.mp hit)
  · intro rejected
    cases rejected with
    | option plan bad =>
      rw [diagnose,plan]
      dsimp only [Bind.bind,Option.bind]
      rw [early_iff.mpr bad]
      rfl
    | combination late =>
      rw [diagnose,late.plan]
      dsimp only [Bind.bind,Option.bind]
      rw [no_early late.gets]
      dsimp only
      rw [reads_iff.mpr late.gets]
      dsimp only [Option.bind]
      rw [first_fault.mpr late.invalid]
      rfl

theorem Rejection.unique {q' events' c'} (x : Rejection k f b q events c)
    (y : Rejection k f b q' events' c') :
    q = q' ∧ events = events' ∧ c = c' := by
  have eq := Option.some.inj ((diagnose_iff.mpr x).symm.trans (diagnose_iff.mpr y))
  exact ⟨congrArg Prod.fst eq,congrArg (fun t => t.2.1) eq,congrArg (fun t => t.2.2) eq⟩

end JsProof.Objects.Temporal.Observed
