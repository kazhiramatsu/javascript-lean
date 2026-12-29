import Test262IteratorProposalForwardHooks

/-! The for-of loop performs GetIterator once. Its cached next is
called with the helper receiver, while the helper in turn calls the
stored source record. When done is true the value is not read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalForward
open Objects
open IteratorTrace (Cell Memory Response nextFn stuck)
open IteratorProposalClosing (Frame readAt)
open IteratorProposalStream (Hooks machine)
open IteratorStream (iteratorKey identityFn)
open IteratorPlan (staticRead static_get)
open Keyed.Constructor (doneKey valueKey nextKey)
open Iteration.Proposal.Group (resume Resumed resumed Presents resumed_array)
open Iteration (Captured Record Moved)
open GeneratorMeta (guarded)

def outer (f : Frame) : Record := ⟨f.helper,.object nextFn⟩

def acquire (h : Memory) (f : Frame) :=
  decide (staticRead h f.helper iteratorKey = some (.object identityFn)) &&
  decide (staticRead h f.helper nextKey = some (.object nextFn))

def Acquired (h : Memory) (f : Frame) :=
  readAt h iteratorKey f.helper identityFn ∧
  (∀ env, IteratorStream.call env identityFn (.object f.helper) [] h = (.normal (.object f.helper),h)) ∧
  ∀ ops, Captured ops h f.helper (.normal (outer f),h)

theorem acquired {f h} (ok : acquire h f = true) : Acquired h f := by
  obtain ⟨found,read⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨static_get (of_decide_eq_true found),fun env => IteratorStream.identity env h f.helper,
    fun _ => ⟨_,static_get (of_decide_eq_true read) _,rfl⟩⟩

def sender (ops : Hooks) (f : Frame) : Hooks where
  callable _ fn := fn == nextFn
  call fn self args h :=
    if fn = nextFn ∧ self = .object f.helper ∧ args = [] then
      match resume (machine ops f) 24 h f.saved .next with
      | some (_,out) => out
      | none => stuck h
    else stuck h

theorem sent {ops : Hooks} {f : Frame} {h t : Memory} {saved i}
    (ok : resume (machine ops f) 24 h f.saved .next = some (saved,.normal (.object i),t)) :
    Iteration.advance (sender ops f) h (outer f).iterator (outer f).method = (.ok i,t) := by
  have called : Keyed.Constructor.call (sender ops f) h (outer f).iterator [] (outer f).method =
      (.normal (.object i),t) := by
    change (sender ops f).call nextFn (.object f.helper) [] h = _
    unfold sender
    dsimp only
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩,ok]
  rw [Iteration.advance,called]

def tick (ops : Hooks) (f : Frame) (h : Memory) : Option (Option Objects.Value × Frame × Memory) := do
  let (saved,.normal (.object i),t) ← resume (machine ops f) 24 h f.saved .next | none
  guard (decide ((IteratorTrace.data t).invalid = false))
  let .primitive (.flag d) ← staticRead t i doneKey | none
  if d then return (none,{f with saved},t)
  return (some (← staticRead t i valueKey),{f with saved},t)

def Tick (ops : Hooks) (f : Frame) (h : Memory) (v : Option Objects.Value) (g : Frame) (t : Memory) :=
  (IteratorTrace.data t).invalid = false ∧
  (∃ saved i, g = {f with saved} ∧
    Resumed (machine ops f) h f.saved .next (saved,.normal (.object i),t) ∧
    Presents (machine ops f) (saved,.normal (.object i),t)) ∧
  Moved (sender ops f) true (outer f) h ((v.map Iteration.Move.item).getD .exhausted,t)

theorem stepped {ops f h v g t} (ok : tick ops f h = some (v,g,t)) :
    Tick ops f h v g t := by
  unfold tick at ok
  obtain ⟨⟨saved,status,u⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | normal result =>
    cases result with
    | object i =>
      obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨x,checked,ok⟩ := Assign.bind_some_iff.mp ok
      cases x with
      | primitive d =>
        cases d with
        | flag b =>
          have flag : Iteration.done (sender ops f) u i = (.ok b,u) := by
            rw [Iteration.done,Iteration.read,get_iff.mp (static_get checked (sender ops f).call)]
            cases b <;> rfl
          have step := sent ran
          cases b with
          | true =>
            cases ok
            exact ⟨of_decide_eq_true (guarded valid),⟨saved,i,rfl,resumed ran,resumed_array (resumed ran)⟩,
              .complete step flag⟩
          | false =>
            obtain ⟨item,read,rest⟩ := Assign.bind_some_iff.mp ok
            cases rest
            refine ⟨of_decide_eq_true (guarded valid),⟨saved,i,rfl,resumed ran,resumed_array (resumed ran)⟩,
              .yielded step flag ?_⟩
            change Iteration.read (sender ops f) valueKey t i = _
            rw [Iteration.read,get_iff.mp (static_get read (sender ops f).call)]
            rfl
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.IteratorProposalForward
