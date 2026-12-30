import Test262SmTargetLexicalEscape

/-!
Each direct call iteration observes the expected operand in the exact saved activation. Constructors run in a second loop only for ordinary functions. Iterations preserve every prior object in the receiver and escaping-result projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetLexical
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)
open SmTargetCall (target same counter loopHead world proto current expected Rounds)
open CallTarget (Frame getNewTarget)

open SmTargetCall (Active step function cell)


def exit (formal : String) (strict construct : Bool) (h t : Store) : Plan → Prop
  | .escape .. => Returned strict construct h t
  | .evaluate .. => SmTargetCall.Action strict (.direct []) construct [expected construct] h t
  | .pause => construct = false ∧ Yielded formal strict h t

-- Every body-local closure is short lived. Allocate separate slots in
-- its evaluation projection, beyond the receiver and escaping result.
def context (strict construct : Bool) (h : Store) : Capture :=
  ⟨frame strict construct h,0,[],h.nodes.length + 3⟩

structure Visit (strict construct : Bool) (p : Program) (_i : Nat) (h t : Store) : Prop where
  entered : (frame strict construct h).args = [expected construct]
  probes : Observations strict (context strict construct h) (expected construct) p.checks
  finish : exit p.formal strict construct h t p.plan
  ready : Active t
  older : ∀ i o, h.node i = some o → t.node i = some o

theorem visit {p : Program} (body : Body p.checks) (strict construct : Bool)
    (allowed : p.plan = .pause → construct = false) (i : Nat) {h} (ready : Active h) :
    ∃ t, Visit strict construct p i h t ∧ Active t := by
  obtain ⟨arguments,actual⟩ := frame_exact strict construct h
  have compared : Observations strict (context strict construct h) (expected construct) p.checks := by
    have ok := body.observes (context strict construct h) strict
    exact actual ▸ show Observations strict (context strict construct h) (frame strict construct h).value p.checks from ok
  have enter := SmTargetCall.action strict (.direct []) construct [expected construct] ready
  have stable := enter.preserves
  cases how : p.plan with
  | escape =>
    have now := stable.1.kept closure
    refine ⟨_,⟨arguments,compared,?_,now,fun _ _ old => Heap.allocate_preserves (stable.2.1 _ _ old) closure⟩,now⟩
    rw [how];exact escaped_ok _ _ ready
  | evaluate =>
    exact ⟨_,⟨arguments,compared,by rw [how]; exact enter,stable.1,stable.2.1⟩,stable.1⟩
  | pause =>
    have now := (ready.kept closure).kept (reply h.nodes.length).object
    refine ⟨_,⟨arguments,compared,?_,now,fun _ _ old =>
      Heap.allocate_preserves (Heap.allocate_preserves old closure) _⟩,now⟩
    rw [how];exact ⟨allowed how,yielded ..⟩

def Trace (strict : Bool) (p : Program) (h t : Store) : Prop :=
  ∃ mid, Rounds p.count (Visit strict false p) 0 p.count h mid ∧
    match p.plan with
    | .pause => t = mid
    | _ => Rounds p.count (Visit strict true p) 0 p.count mid t

theorem complete {p : Program} (body : Body p.checks) (bound : p.count ≤ 2^53)
    (strict : Bool) {h} (ready : Active h) : ∃ t, Trace strict p h t := by
  obtain ⟨mid,calls,active⟩ := SmTargetCall.execute (effect:=Visit strict false p) bound
    (fun i _ _ ok => visit body strict false (fun _ => rfl) i ok) p.count (Nat.zero_add _) ready
  have use : p.plan ≠ .pause → ∃ t, Rounds p.count (Visit strict true p) 0 p.count mid t := by
    intro no
    obtain ⟨t,news,_⟩ := SmTargetCall.execute (effect:=Visit strict true p) bound
      (fun i _ _ ok => visit body strict true (fun eq => False.elim (no eq)) i ok)
      p.count (Nat.zero_add _) active
    exact ⟨t,news⟩
  cases how : p.plan with
  | pause => exact ⟨mid,mid,calls,by rw [how]⟩
  | escape | evaluate =>
    obtain ⟨t,done⟩ := use (by rw [how];intro e;cases e)
    exact ⟨t,mid,calls,by rw [how];exact done⟩

end JsProof.Test262.SmTargetLexical
