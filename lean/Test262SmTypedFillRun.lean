import Test262SmTypedFillRead

/-!
ECMA-262 2025 §23.2.3.9 steps 1–15. Even with length zero and both offsets omitted the method converts its argument, computes the interval and checks the changed receiver again. Keep the effectful conversion and the precise TypeError completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFill
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrays.Ranges (Ops)

open SmTypedLoop (Literal drain Visits Completed)
open SmTypedHook (Timing ops start last value)
open TryCatch (World)

open TypedArrays.Ranges (Runs fill_lost)

def fill : TypedArrayBrands.Entry := ⟨7,.prototype,"fill",1,.validate⟩
def query := TypedArrays.Ranges.Request.fill value .undef .undef

structure Attempt (d : Timing) (v n : Nat) (h t : World) : Prop where
  bounded : n ≤ 4096
  lookup : SmTypedHook.Lookup n fill [value]
  callback : SmTypedHook.Detached n d v
  execution : TypedArrays.Ranges.Runs (ops n d v) (start n d) query (.typeError,last d)
  caught : Checked .typeError h t

theorem attempt (d : Timing) (v : Nat) {n h} (ok : n ≤ 4096) (ready : Ready h) :
    Attempt d v n h (next .typeError h) := by
  have effect := SmTypedHook.detached ok d v
  have entry : (ops n d v).check (start n d) = some n := by
    cases d <;> exact (SmTypedHook.begun ok).2
  refine ⟨ok,SmTypedHook.linked effect.constructed rfl rfl _,effect,
    .valid entry ?_,ready.checked _⟩
  exact .normal effect.converted (.normal (a:=.nan) (t:=last d) rfl
    (.normal (a:=n) (t:=last d) rfl (fill_lost _ _ _ effect.bounds)))

theorem visits_iff {xs : List Nat} {d v h} (ready : Ready h) :
    xs.all (fun n => decide (n ≤ 4096)) = true ↔
      ∃ t, Visits (Attempt d v) xs h t ∧ Ready t := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,.done,ready⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨head,tail⟩
      obtain ⟨t,steps,good⟩ := (ih (ready.after .typeError)).mp tail
      exact ⟨t,.more (attempt d v (of_decide_eq_true head) ready) steps,good⟩
    · rintro ⟨t,steps,good⟩
      cases steps with
      | more first rest =>
        have after := ready.after .typeError
        rw [← first.caught.exactHeap] at after
        exact ⟨decide_eq_true first.bounded,(ih after).mpr ⟨t,rest,good⟩⟩

theorem visit_count {d v xs h t} (ok : Visits (Attempt d v) xs h t) :
    t.nodes.length = h.nodes.length + xs.length := by
  induction ok with
  | done => rfl
  | more a _ ih => rw [ih,a.caught.effects.1,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

def Batch.ok (b : Batch) :=
  decide (drain (b.lengths.map num) = some ()) &&
    b.lengths.all (fun n => decide (n ≤ 4096))

def Batch.Loop (d : Timing) (b : Batch) (h t : World) :=
  Completed num (Attempt d b.argument) b.lengths h t ∧ Ready t

theorem checked_iff {b : Batch} {h d} (ready : Ready h) :
    b.ok = true ↔ ∃ t, b.Loop d h t := by
  rw [Batch.ok,Bool.and_eq_true,decide_eq_true_eq,SmTypedLoop.drain_iff,
    visits_iff (d:=d) (v:=b.argument) ready]
  constructor
  · rintro ⟨literal,t,steps,valid⟩
    exact ⟨t,SmTypedLoop.completed_iff.mpr ⟨literal,steps⟩,valid⟩
  · rintro ⟨t,steps,valid⟩
    obtain ⟨literal,body⟩ := SmTypedLoop.completed_iff.mp steps
    exact ⟨literal,t,body,valid⟩

end JsProof.Test262.SmTypedFill
