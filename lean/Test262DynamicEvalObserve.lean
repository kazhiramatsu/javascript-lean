import Test262DynamicEvalFrame
import Test262DynamicHandledThen

/-!
Each property check resolves the live export then compares the primitive value using Test262 SameValue. Execution stops immediately on the first mismatch. A missing model operation remains unsupported. All successful traces have exactly one observation for every source assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicEval
open DynamicArgument (Namespace Claim)
open Objects.Assign (bind_some_iff)

structure Verdict where
  count : Nat
  passed : Bool
  deriving Repr, DecidableEq

def satisfies (m : Namespace) (c : Claim) : Prop :=
  m.read c.key = some (.value (.scalar c.expected))

def compare (m : Namespace) (c : Claim) : Option Bool := do
  let .value (.scalar actual) ← m.read c.key | none
  return Harness.same actual c.expected

theorem compare_iff {m c} : compare m c = some true ↔ satisfies m c := by
  constructor
  · intro h
    unfold compare at h
    obtain ⟨out,read,h⟩ := bind_some_iff.mp h
    cases out with
    | raised => cases h
    | value v =>
      cases v with
      | space | globalObject | callable => cases h
      | scalar d =>
        have eq := (Harness.same_iff _ _).mp (Option.some.inj h)
        rw [eq] at read
        exact read
  · intro h
    unfold compare
    refine bind_some_iff.mpr ⟨_,h,?_⟩
    dsimp only
    rw [(Harness.same_iff _ _).mpr rfl]
    rfl

def observe (m : Namespace) : List Claim → Option Verdict
  | [] => some ⟨0,true⟩
  | c :: cs => do
    if ← compare m c then
      let v ← observe m cs
      return ⟨v.count+1,v.passed⟩
    else pure ⟨1,false⟩

theorem wrong {m c d} (got : Namespace.read m c.key = some (.value (.scalar d)))
    (different : d ≠ c.expected) (tail : List Claim) :
    observe m (c::tail) = some ⟨1,false⟩ := by
  have mismatch : compare m c = some false := by
    unfold compare
    refine bind_some_iff.mpr ⟨_,got,?_⟩
    have diff := Bool.eq_false_iff.mpr (fun yes => different ((Harness.same_iff _ _).mp yes))
    exact congrArg some diff
  rw [observe,mismatch];rfl

def All (m : Namespace) (cs : List Claim) := ∀ c ∈ cs, satisfies m c

theorem every {m cs v} (step : observe m cs = some v) (ok : v.passed = true) :
    v.count = cs.length ∧ All m cs := by
  induction cs generalizing v with
  | nil => cases step; exact ⟨rfl,by intro c h; cases h⟩
  | cons c cs ih =>
    rw [observe] at step
    obtain ⟨b,read,h⟩ := bind_some_iff.mp step
    cases b with
    | false => cases h; cases ok
    | true =>
      obtain ⟨rest,run,h⟩ := bind_some_iff.mp h
      cases h
      obtain ⟨size,all⟩ := ih run ok
      refine ⟨congrArg Nat.succ size,?_⟩
      intro x member
      cases member with
      | head => exact compare_iff.mp read
      | tail _ t => exact all _ t

theorem succeeds {m cs} (h : All m cs) : observe m cs = some ⟨cs.length,true⟩ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have head := compare_iff.mpr (h c (.head _))
    have tail := ih (fun x hx => h x (.tail _ hx))
    rw [observe,head,Option.bind_eq_bind,Option.bind_some]
    exact bind_some_iff.mpr ⟨_,tail,rfl⟩

theorem success_iff {m cs} : observe m cs = some ⟨cs.length,true⟩ ↔ All m cs :=
  ⟨fun h => (every h rfl).2,succeeds⟩

end JsProof.Test262.DynamicEval
