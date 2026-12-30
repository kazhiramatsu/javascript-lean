import Test262RegExpDuckFinally

/-! RegExpExec selects a callable through the ordinary exec property.
The accepted bodies can forward only one already converted string.
An unexpected callback or receiver has no derivation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuck
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)

def execId (x : Instance) := if x.duck then execFn else builtinExec

def call (x : Instance) (hook : Option Hook) (h : World) (fn recv : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [.primitive (.text s)] =>
    if fn = .object (execId x) ∧ recv = .object x.id then
      if x.duck then delegate x hook s h else intrinsic x hook s h
    else none
  | _ => none

def Called (x : Instance) (hook : Option Hook) (h : World)
    (fn recv : Objects.Value) (args : List Objects.Value) (out : Outcome State Objects.Value) :=
  fn = .object (execId x) ∧ recv = .object x.id ∧
    ∃ s, args = [.primitive (.text s)] ∧
      if x.duck then Delegated x hook s h out else Intrinsic x hook s h out

theorem called (ok : call x hook h fn recv args = some out) : Called x hook h fn recv args out := by
  unfold call at ok
  split at ok
  next s =>
    split at ok
    next hit =>
      refine ⟨hit.1,hit.2,s,rfl,?_⟩
      split at ok
      next duck => rw [ite_eq_left duck]; exact delegated ok
      next direct => rw [ite_eq_right direct]; exact intrinsic_call ok
    next => cases ok
  next => cases ok

def dispatch (x : Instance) (hook : Option Hook) : RegExpExec.Ops State :=
  {writer x with
    strings.conversion.callable := fun _ f => decide (f = .object (execId x))
    strings.conversion.call := call x hook
    branded := fun _ i => decide (i = x.pair.j)}

theorem dispatched {x : Instance} {hook : Option Hook}
    (ok : RegExpExec.call (dispatch x hook) i s fn h = some out) :
    Called x hook h fn (.object i) [.primitive (.text s)] out := called ok

def completed (fail : Bool) (out : Outcome State Objects.Value) : Option World :=
  match out with
  | (.normal _,t) => if fail then none else some t
  | (.typeError,t) => if fail then some t else none
  | (.throwValue _,_) => none

inductive Completed : Bool → Outcome State Objects.Value → World → Prop where
  | returned : Completed false (.normal v,h) h
  | refused : Completed true (.typeError,h) h

theorem finished (ok : completed fail out = some t) : Completed fail out t := by
  obtain ⟨c,h⟩ := out
  cases c <;> cases fail <;> cases ok
  · exact .returned
  · exact .refused

end JsProof.Test262.RegExpDuck
