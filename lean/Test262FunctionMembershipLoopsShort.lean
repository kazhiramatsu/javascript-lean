import Test262FunctionMembershipLoopsChained

/-! Repetition over the actual values from the sparse array iterator. A fixed body may be reused precisely because it preserves the retained heap projection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

inductive Subjects (p : Prop) : List V → Prop where
  | done : Subjects p []
  | next : p → Subjects p vs → Subjects p (.undef :: vs)

def Many (n : Nat) (p : Prop) :=
  Iteration.Indexed.Holes.Drains n ∧ Subjects p (List.replicate n .undef)

theorem many {n p} (small : n ≤ Arrays.maxLength) (ok : p) : Many n p := by
  refine ⟨Iteration.Indexed.Holes.drains small,?_⟩
  clear small
  induction n with
  | zero => exact .done
  | succ i ih => rw [List.replicate_succ]; exact .next ok ih

def withSecond := (simple.allocate fn).2

def PairTest (answer : Bool) :=
  Picked withSecond localFn tag overrideFn ∧
  (constantRoute true).Applied withSecond (.object 16) (.object localFn) (.normal answer,withSecond)

def PairChecks (n : Nat) (first later : Bool) :=
  Defined FunctionMembership.initial localFn true overrideFn simple ∧
  PairTest first ∧ Many n (PairTest later)

theorem pairChecks {n} (small : n ≤ Arrays.maxLength) : PairChecks n true true := by
  have each : PairTest true := ⟨get_iff.mpr rfl,RelationOrder.InstanceOps.run_iff.mp (by rfl')⟩
  exact ⟨setup.1,each,many small each⟩

end JsProof.Test262.FunctionMembershipLoops
