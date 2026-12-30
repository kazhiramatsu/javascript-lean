import Test262RegExpReceiverTerms
import ObjectGlobalVarWrite

/-! Each assertion first gets the actual RegExp method and its inherited
call. The call forwards exactly the assigned receiver and an empty list.
All induced TypeErrors leave the heap after var assignment unchanged. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReceiver
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method primitive Rejects)
open SpeciesMeta (Family World root base fnProto symbol sees seen refers)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open Values (Datum)

structure Ops where
  matcher : RegExpMatches.Ops Unit
  render : RegExpReplace.Renderer Unit
  search : RegExpExec.Ops Unit
  split : RegExpSplit.Ops Unit

def enabled (m : Method) (h : World) (i : ObjectId) :=
  decide (i = entryId m ∧ h.node i = some (methodNode m))

def invoke (m : Method) (o : Ops) : FunctionDispatch.Invoke Unit := fun h i v args =>
  if i = entryId m ∧ args = [] then
    match m with
    | .matching => RegExpMatches.run o.matcher h v .undef
    | .replace => RegExpReplace.run o.matcher o.render h v .undef .undef
    | .search => RegExpQuery.run o.search h v .undef
    | .split => RegExpSplit.run o.split h v .undef .undef
  else none

def Dispatches (h : World) (m : Method) (v : Objects.Value) :=
  ∀ read ops, FunctionDispatch.run (enabled m) read (invoke m ops) h v (.call [])
      (.object (entryId m)) = some (.typeError,h)

theorem dispatched (got : Resolved h m) (prim : primitive v = true) :
    Dispatches h m v := by
  intro read ops
  have good : enabled m h (entryId m) = true := decide_eq_true ⟨rfl,got.builtin⟩
  apply (FunctionDispatch.callable good).mpr
  apply FunctionDispatch.Forwarded.called (vs := []) (t := h) rfl
  unfold invoke
  rw [ite_eq_left (And.intro rfl rfl)]
  obtain ⟨matchErr,replaceErr,searchErr,splitErr⟩ := Objects.RegExpReceiver.always h prim
  cases m with
  | matching => exact matchErr _ _
  | replace => exact replaceErr _ _ _ _
  | search => exact searchErr _ _
  | split => exact splitErr _ _ _

def action (p : Program) : Indexed.Action Unit := fun h v => do
  let glob ← h.node root
  let .data old .. ← glob.own (key p.name) | none
  let next ← GlobalVar.write root h (key p.name) old v
  guard (resolves next p.method && primitive v && p.expectTypeError)
  return next

structure Assertion (p : Program) (h : World) (v : Objects.Value) (t : World) : Prop where
  assigned : ∃ old, ∀ getter strict, GlobalVar.Assigned root getter strict h (key p.name) old v t
  callee : Resolved t p.method
  receiver : primitive v = true
  expected : p.expectTypeError = true
  exception : Rejects p.method t v
  call : Dispatches t p.method v

theorem assertion (ok : action p h v = some t) : Assertion p h v t := by
  obtain ⟨glob,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨desc,_,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    obtain ⟨u,wrote,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,held,rest⟩ := Assign.bind_some_iff.mp rest
    cases rest
    obtain ⟨both,error⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded held)
    obtain ⟨methods,prim⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨⟨_,fun getter strict => GlobalVar.assigned getter wrote strict⟩,resolved methods,
      prim,error,Objects.RegExpReceiver.rejected _ _ prim,dispatched (resolved methods) prim⟩
  next => cases rest

end JsProof.Test262.RegExpReceiver
