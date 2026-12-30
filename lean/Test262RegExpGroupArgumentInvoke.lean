import Test262RegExpGroupArgumentScan
import Test262StringNormalArgument

/-! Evaluate .replace first, then the literal and the fresh callback,
then dispatch @@replace on the new RegExp. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpGroupArgument
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (declare declared)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)
open RegExpReplaceCounter (request fnObj)
open Strings.Protocol (getV Executed)

def dispatch (x : Frame) (target : String) (fn : ObjectId) (h : World) (f r : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [a,b] => if f = .object StringFlags.replace then
      RegExpSubstitution.applyCall (installed x target fn) h r a b else none
  | _ => none

def protocol (x : Frame) (target : String) (fn : ObjectId) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x target fn}

def invoke (p : Program) (h : World) : Option (Text × World) := do
  let u ← StringNormalArgument.method (RegExpTemplate.site false) h (text p.subject)
  let (x,v) ← create p.source u
  let (fn,w) := v.allocate fnObj
  let (.normal (.object f),b) ← getV (protocol x p.actual fn) w (request x p.subject fn) | none
  guard (decide (f = StringFlags.replace))
  once x p.actual fn p.subject b

def Invoked (p : Program) (h : World) (out : Text) (t : World) :=
  ∃ u x v fn w b,
    StringMethodLoan.Resolved (RegExpTemplate.site false) h (text p.subject) u ∧
    Created p.source u x v ∧ v.node fn = none ∧ v.allocate fnObj = (fn,w) ∧
    getV (protocol x p.actual fn) w (request x p.subject fn) =
      some (.normal (.object StringFlags.replace),b) ∧
    Executed .es2025 (protocol x p.actual fn) (request x p.subject fn) w
      (.normal (some (text out)),t) ∧
    RegExpSubstitution.Applied (installed x p.actual fn) b (.object x.id) (text p.subject) (.object fn)
      (.normal (text out),t) ∧
    Visited x p.actual fn p.subject b out t

theorem invoked (ok : invoke p h = some (out,t)) : Invoked p h out t := by
  obtain ⟨u,found,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,v⟩,rx,a⟩ := Assign.bind_some_iff.mp a
  obtain ⟨_,symbol,b⟩ := Assign.bind_some_iff.mp a
  split at b
  next f l =>
    obtain ⟨_,equal,walk⟩ := Assign.bind_some_iff.mp b
    rw [of_decide_eq_true (GeneratorMeta.guarded equal)] at symbol
    obtain ⟨order,done⟩ := visited walk
    refine ⟨u,x,v,_,_,l,StringNormalArgument.found found,created rx,v.allocate_fresh fnObj,
      rfl,symbol,?_,done,order⟩
    exact .normal symbol (.called (out := (.normal (text out),t)) rfl rfl
      (RegExpSubstitution.applied_iff.mpr done))
  next => cases b

end JsProof.Test262.RegExpGroupArgument
