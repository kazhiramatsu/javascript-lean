import Test262AsyncSelfThrowInvoke

/-!
Resume the await with a throw completion. Run ordinary try/catch/finally, including constructor checks, catch frame cleanup and the later read of the caught flag. The only retained part of the unused assertion message is the success of its conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfThrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)

theorem launched {strict request s p} (ok : launch strict request s = some p) :
    ∃ input u ctor t, prepare strict s request = some (input,u) ∧
      p.argument = input.func.value ∧ p.slot = u.jobs.fresh ∧
      fetch strict "Promise" p.state.world = some ctor ∧
      HasInstance.ResultOf AsyncSelf.instanceOps p.state.world ctor p.promise (.normal true,t) := by
  obtain ⟨⟨input,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,probe,last⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨ctor,t,get,ins⟩ := AsyncSelf.asserted probe
  cases last
  exact ⟨input,u,ctor,t,read,rfl,rfl,get,ins⟩

theorem then_exception {strict dst target s v name t}
    (ok : process strict dst target s (.thenThrow v name) = some t) :
    hasMethod s.world v = some () ∧
    ∃ e h, HarnessSelf.Body.invoke strict (.construct name) s.world = some (.thrown e,h) ∧
      failure strict dst target.lead target.name .badThen {(reserve s).2 with world := h} = some t := by
  obtain ⟨⟨⟩,meth,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,h⟩,body,last⟩ := Assign.bind_some_iff.mp rest
  cases c <;> try cases last; done
  exact ⟨meth,_,h,body,last⟩

-- Projection of ToPrimitive(default) then ToString in an assertion message.
-- These objects have no user conversion hooks. ValueOf returns the receiver,
-- Object#toString produces a tag, Function#toString the available source.
def diagnostic (h : World) : V → Option Unit
  | .object i => do
    let method ← property h (.object i) "toString"
    if method = .object 33 then
      let _ ← HarnessSelf.objectTag h i
      pure ()
    else
      guard (method = .object 34)
      let o ← h.node i
      guard (o.prototype = some 27)
  | .primitive (.text _) => some ()
  | .primitive (.number n) => guard (n = .ofNat 10)
  | .primitive .null | .primitive .undef => some ()
  | _ => none

def onError (strict : Bool) (helper : Bool) (name : String) : Action := fun h => do
  let t ← write strict "caught" (flag true) h
  let e ← fetch strict name t
  let actual ← property t e "constructor"
  let expected ← fetch strict "Test262Error" t
  if !helper then
    let ctor ← property t e "constructor"
    let _ ← readName t ctor
  guard (returns .same actual expected)
  HarnessSelf.normal t

def cleanup (strict helper : Bool) (arg : V) : Action := fun h => do
  let caught ← fetch strict "caught" h
  if helper then diagnostic h arg
  guard (returns .truth caught .undef)
  HarnessSelf.normal h

def attempt (r : Outcome) : Action := fun h => do
  match r with
  | .fulfilled v => pure (.normal (some (← decode v)),h)
  | .rejected e => pure (.thrown (← decode e),h)

def handler (strict helper : Bool) :=
  let x := if helper then "e" else "err"
  TryCatch.catchAs x (onError strict helper x)

def caught (strict helper : Bool) (arg : V) (r : Outcome) (h : World) : Option World := do
  guard (fetch strict "caught" h = some (flag false))
  let (.normal _,t) ← TryFlow.run .undef (attempt r) (some (handler strict helper))
    (some (cleanup strict helper arg)) h | none
  guard (fetch strict "caught" t = some (flag true))
  pure t

theorem caught_execution {strict helper arg r h t}
    (ok : caught strict helper arg r h = some t) :
    fetch strict "caught" h = some (flag false) ∧
    (∃ slot, TryFlow.Execution .undef (attempt r) (some (handler strict helper))
      (some (cleanup strict helper arg)) h (.normal slot,t)) ∧
    fetch strict "caught" t = some (flag true) := by
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,u⟩,effect,rest⟩ := Assign.bind_some_iff.mp rest
  cases c <;> try cases rest; done
  obtain ⟨_,flagged,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨gate.mp first,⟨_,TryFlow.run_iff.mp effect⟩,gate.mp flagged⟩

def observe (strict : Bool) (kind : Check) (arg : V) (r : Outcome) (s : State) : Option State :=
  match kind with
  | .success => do
    guard (r = void)
    pure {s with calls := s.calls ++ [[]]}
  | _ => do
    let h ← caught strict (kind = .helper) arg r s.world
    let .rejected err := r | none
    let e ← decode err
    pure {s with world := h, calls := s.calls ++ [[e]]}

theorem accepted {strict kind arg r s t} (ok : observe strict kind arg r s = some t) :
    (kind = .success ∧ r = void ∧ t.calls = s.calls ++ [[]]) ∨
    (∃ v e, r = .rejected v ∧ decode v = some e ∧
      caught strict (kind = .helper) arg r s.world = some t.world ∧ t.calls = s.calls ++ [[e]]) := by
  cases kind with
  | success =>
    obtain ⟨_,ready,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .inl ⟨rfl,gate.mp ready,rfl⟩
  | caught | helper =>
    obtain ⟨u,thrown,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | fulfilled => cases rest
    | rejected v =>
      obtain ⟨e,read,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      exact .inr ⟨v,e,rfl,read,thrown,rfl⟩

end JsProof.Test262.AsyncSelfThrow
