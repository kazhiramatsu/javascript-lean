import Test262IteratorProposalGroups

/-! Source and grouping helper share a heap. A direct call on
the source changes the remaining sequence without touching the
helper's suspended cursor. The return address and method identity
are checked at each public operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalInterleave
open Objects
open GeneratorMeta (V key guarded)
open IteratorProposalSequence (State Memory data Read Frame hooks send)
open IteratorPlan (staticRead static_get)
open Iteration.Proposal.Group (Resumed Presents resumed)
open Iteration.Helper (Request)

inductive Operation where
  | generator
  | helper
  | leave
  deriving Repr, Lean.ToExpr

def owner (f : Frame) : Operation → ObjectId
  | .helper => f.helper
  | .generator | .leave => f.source

def method : Operation → ObjectId
  | .helper => IteratorTrace.nextFn
  | .generator => IteratorCrossBrand.nextFn
  | .leave => IteratorCrossBrand.leaveFn

def property : Operation → Key
  | .leave => Assignment.Closing.returnKey
  | .helper | .generator => Keyed.Constructor.nextKey

def invoke (f : Frame) (h : Memory) (op : Operation) : IteratorProposalSequence.Answer :=
  match op with
  | .helper => send f h .next
  | .leave | .generator => (hooks f.source).call (method op) (.object f.source) [] h

def perform (f : Frame) (h : Memory) (op : Operation) : Option (ObjectId × Memory) := do
  guard (decide (staticRead h (owner f op) (property op) = some (.object (method op))))
  let (.normal (.object i),t) := invoke f h op | none
  guard (decide ((data t).invalid = false))
  return (i,t)

def Called (f : Frame) (h : Memory) (i : ObjectId) (t : Memory) : Operation → Prop
  | .helper =>
    ∃ out, Resumed f.machine h (data h).saved .next out ∧ Presents f.machine out ∧
      IteratorProposalSequence.register out = (.normal (.object i),t)
  | .generator => IteratorProposalSequence.advance h = (.normal (.object i),t)
  | .leave => IteratorProposalSequence.leave h = (.normal (.object i),t)

def Performed (f : Frame) (h : Memory) (op : Operation) (i : ObjectId) (t : Memory) :=
  Read h (owner f op) (property op) (.object (method op)) ∧
    (data t).invalid = false ∧ Called f h i t op

theorem called {f h i t op}
    (ran : invoke f h op = (.normal (.object i),t)) (valid : (data t).invalid = false) :
    Called f h i t op := by
  cases op with
  | helper =>
    change send f h .next = _ at ran
    have kept : (data (send f h .next).2).invalid = false := by rw [ran]; exact valid
    obtain ⟨out,resumed,fresh,eq⟩ := IteratorProposalSequence.sent kept
    exact ⟨out,resumed,fresh rfl,eq.symm.trans ran⟩
  | generator =>
    change (hooks f.source).call IteratorCrossBrand.nextFn (.object f.source) [] h = _ at ran
    unfold hooks at ran
    dsimp only at ran
    rw [ite_eq_left ⟨rfl,rfl⟩,ite_eq_left rfl] at ran
    exact ran
  | leave =>
    change (hooks f.source).call IteratorCrossBrand.leaveFn (.object f.source) [] h = _ at ran
    unfold hooks at ran
    dsimp only at ran
    rw [ite_eq_left ⟨rfl,rfl⟩,ite_eq_right (by decide),ite_eq_left rfl] at ran
    exact ran

theorem performed {f h op i t} (ok : perform f h op = some (i,t)) : Performed f h op i t := by
  unfold perform at ok
  obtain ⟨_,field,ok⟩ := Assign.bind_some_iff.mp ok
  cases ran : invoke f h op with
  | mk status u =>
    rw [ran] at ok
    cases status with
    | normal v =>
      cases v with
      | object j =>
        obtain ⟨_,guardedOk,ok⟩ := Assign.bind_some_iff.mp ok
        cases ok
        have valid := of_decide_eq_true (guarded guardedOk)
        exact ⟨static_get (of_decide_eq_true (guarded field)),valid,called ran valid⟩
      | _ => cases ok
    | _ => cases ok

theorem independent {f h op i t} (ok : Performed f h op i t)
    (source : op ≠ .helper) :
    (data t).saved = (data h).saved ∧ t.extra.phase = h.extra.phase := by
  obtain ⟨_,_,ran⟩ := ok
  cases op with
  | helper => exact False.elim (source rfl)
  | leave => unfold Called at ran; cases ran; exact ⟨rfl,rfl⟩
  | generator =>
    change IteratorProposalSequence.advance h = _ at ran
    unfold IteratorProposalSequence.advance at ran
    dsimp only at ran
    cases xs : (data h).remaining <;> rw [xs] at ran <;> cases ran <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.IteratorProposalInterleave
