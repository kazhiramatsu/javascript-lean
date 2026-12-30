import Test262RegExpDollarSuffixScan
import Test262StringNormalArgument

/-! Install a fresh exec, resolve the borrowed string method, then read
and invoke the receiver's inherited @@replace with the evaluated args. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpDollarSuffix
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text Frame library)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)
open RegExpReplace (apostrophe)
open Strings.Protocol (Input getV Executed)

def request (r : Row) : Input := ⟨.replace,text r.subject,.object rx,text apostrophe⟩

def dispatch (r : Row) (fn : ObjectId) (h : World) (f recv : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [a,b] => if f = .object StringFlags.replace then
      RegExpSubstitution.applyCall (installed r fn) h recv a b else none
  | _ => none

def protocol (r : Row) (fn : ObjectId) : Strings.Protocol.Ops State :=
  {StringFlags.ops frame.scope with strings.conversion.call := dispatch r fn}

def invoke (r : Row) (h : World) : Option (Text × World) := do
  let (fn,u) ← assign h
  let v ← StringNormalArgument.method (RegExpTemplate.site false) u (text r.subject)
  let (.normal (.object f),b) ← getV (protocol r fn) v (request r) | none
  guard (decide (f = StringFlags.replace))
  render r fn b

def Invoked (r : Row) (h : World) (out : Text) (t : World) :=
  ∃ fn u v b, Assigned h fn u ∧
    StringMethodLoan.Resolved (RegExpTemplate.site false) u (text r.subject) v ∧
    getV (protocol r fn) v (request r) = some (.normal (.object StringFlags.replace),b) ∧
    Executed .es2025 (protocol r fn) (request r) v (.normal (some (text out)),t) ∧
    Rendered r fn b out t

theorem invoked (ok : invoke r h = some (out,t)) : Invoked r h out t := by
  obtain ⟨⟨fn,u⟩,set,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,found,a⟩ := Assign.bind_some_iff.mp a
  obtain ⟨_,symbol,b⟩ := Assign.bind_some_iff.mp a
  split at b
  next f w =>
    obtain ⟨_,equal,step⟩ := Assign.bind_some_iff.mp b
    rw [of_decide_eq_true (GeneratorMeta.guarded equal)] at symbol
    obtain ⟨observed,done⟩ := rendered step
    refine ⟨fn,u,v,w,assigned set,StringNormalArgument.found found,symbol,?_,observed⟩
    exact .normal symbol (.called (out := (.normal (text out),t)) rfl rfl
      (RegExpSubstitution.applied_iff.mpr done))
  next => cases b

end JsProof.Test262.RegExpDollarSuffix
