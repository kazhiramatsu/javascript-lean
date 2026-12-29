import Test262IteratorProposalStream

/-! Reading next on the helper is separate from the stored callback.
An inner step always uses the stored record. A normal array result
must be freshly allocated before the ordinary iterator result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalStream
open Objects
open IteratorTrace (Memory Registers data arrayProto nextFn root)
open IteratorProposalClosing (Frame readAt)
open IteratorPlan (staticRead static_get)
open Iteration.Proposal.Group (Machine Resumed Presents resume resumed resumed_array)
open Keyed.Constructor (nextKey)
open GeneratorMeta (guarded)

def machine (ops : Hooks) (f : Frame) : Machine Registers :=
  ⟨ops,f.record,arrayProto,root⟩

def advance (ops : Hooks) (f : Frame) (h : Memory) : Option (ObjectId × Frame × Memory) := do
  guard (decide (staticRead h f.helper nextKey = some (.object nextFn)))
  let (saved,.normal (.object i),t) ← resume (machine ops f) 24 h f.saved .next | none
  guard (decide ((data t).invalid = false))
  return (i,{f with saved},t)

def Advanced (ops : Hooks) (f : Frame) (h : Memory) (i : ObjectId) (g : Frame) (t : Memory) :=
  readAt h nextKey f.helper nextFn ∧ (data t).invalid = false ∧
  ∃ saved, g = {f with saved} ∧
    Resumed (machine ops f) h f.saved .next (saved,.normal (.object i),t) ∧
    Presents (machine ops f) (saved,.normal (.object i),t)

theorem advanced {ops f h i g t} (ok : advance ops f h = some (i,g,t)) :
    Advanced ops f h i g t := by
  unfold advance at ok
  obtain ⟨_,field,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨saved,status,u⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | normal value =>
    cases value with
    | object j =>
      obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact ⟨static_get (of_decide_eq_true (guarded field)),of_decide_eq_true (guarded valid),
        saved,rfl,resumed ran,resumed_array (resumed ran)⟩
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.IteratorProposalStream
