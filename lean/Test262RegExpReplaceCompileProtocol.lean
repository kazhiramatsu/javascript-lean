import Test262RegExpReplaceCompileTrace

/-! Both the symbol method and the String method pass a real callable
as their replacement argument. The method source determines lookup
order and the call route, while the replacement collector is shared. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceCompile
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open Strings.Protocol (Input getV Executed)

def fnObject := proto functionPrototype

def site : StringMethodLoan.Site := ⟨key "replace",RegExpLiveCursor.initial.nodes.length⟩

def initial : World :=
  let h := RegExpLiveCursor.initial
  let s := ((h.node 13).getD {}).put site.key (BoxedBrand.link site.id)
  let t := h.setNode 13 s
  {t with nodes := t.nodes ++ [fnObject]}

def request (x : Receiver) (s : Text) (fn : ObjectId) : Input :=
  ⟨.replace,text s,.object x.id,.object fn⟩

def dispatch (x : Receiver) (act : Action) (fn : ObjectId) (h : World) (f r : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject,replacement] => if f = .object StringFlags.replace then
      applyCall (installed x act fn) h r subject replacement else none
  | _ => none

def protocol (x : Receiver) (act : Action) (fn : ObjectId) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x act fn}

def send (x : Receiver) (act : Action) (fn : ObjectId) (s : Text) (h : World)
    (direct : Bool) : Option (Text × World) := do
  if direct then
    let (.normal (.primitive (.text answer)),t) ←
      applyCall (installed x act fn) h (.object x.id) (text s) (.object fn) | none
    return (answer,t)
  else
    let (.normal (some (.primitive (.text answer))),t) ←
      Strings.Protocol.run .es2025 (protocol x act fn) (request x s fn) h | none
    return (answer,t)

structure Sent (x : Receiver) (e : Edit) (act : Action) (P : Effect) (fn : ObjectId)
    (s : Text) (h : World) (direct : Bool) (answer : Text) (t : World) (pre : Slots) : Prop where
  route : direct = false → Executed .es2025 (protocol x act fn) (request x s fn) h
    (.normal (some (text answer)),t)
  delivered : ∃ v post,
    (direct = true ∧ v = h ∨ direct = false ∧ ∃ z, getV (protocol x act fn) z (request x s fn) =
      some (.normal (.object StringFlags.replace),v)) ∧
    Applied (installed x act fn) v (.object x.id) (text s) (.object fn) (.normal (text answer),t) ∧
    Ordered x e act P fn (text s) v t pre post

theorem sent {pre : Slots} (link : Implements x e act P) (brand : pre x.id = some x.prior)
    (ok : send x act fn s h direct = some (answer,t)) :
    Sent x e act P fn s h direct answer t pre := by
  unfold send at ok
  split at ok
  next yes =>
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next =>
      cases tail
      have done := applied_iff.mp hit
      obtain ⟨post,all⟩ := ordered link brand done
      exact ⟨(fun no => by cases yes.symm.trans no),h,post,.inl ⟨yes,rfl⟩,done,all⟩
    next => cases tail
  next no =>
    obtain ⟨_,call,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next =>
      cases tail
      have ran := Strings.Protocol.run_iff.mp call
      obtain ⟨b,f,v,read,_,_,hit⟩ := ran.returned
      change dispatch x act fn v f (.object x.id) [text s,.object fn] = _ at hit
      rw [dispatch] at hit
      split at hit
      next same =>
        subst f
        have done := applied_iff.mp hit
        obtain ⟨post,all⟩ := ordered link brand done
        exact ⟨fun _ => ran,v,post,.inr ⟨Bool.eq_false_iff.mpr no,b,read⟩,done,all⟩
      next => cases hit
    next => cases tail

end JsProof.Test262.RegExpReplaceCompile
