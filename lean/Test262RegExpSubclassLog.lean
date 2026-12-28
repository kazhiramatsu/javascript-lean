import Test262RegExpSubclassReplace
import Test262StringCallbackLogObserve

/-! The ordinary replacer is defined outside the class. Both it
and the earlier function expression use the Script's strictness.
Rest and spread use the pristine array iterator. Each row is
appended by the ordinary one-element push rule. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSubclassCallback
open Objects
open StringScripts (World)
open RegExpSubclass (Scene fn rest Rest packed methodPath)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open Strings.CallbackLog (bindThis push Pushed)
open PrimitiveHome (key)
open Values (Text)

def array : Object := (RegExpSubclass.initial.node 1).getD {}
def global : Object := (RegExpSubclass.initial.node globalId).getD {}
def pushId := RegExpSubclass.initial.nodes.length
def stringCtor := pushId+1
def stringObject := StringScripts.proto RegExpIterator.functionPrototype
  [(key "prototype",.data (.object 13) false false false)]
def initial : Scene :=
  let h := RegExpSubclass.initial
  let u := h.setNode 1 (array.put (key "push") (ClassDefinition.method pushId))
  let t := u.setNode globalId (global.put (key "String") (BoxedBrand.link stringCtor))
  ⟨{t with nodes := t.nodes ++ [fn,stringObject]},none,.value,0⟩

def stringPath : List Lookup := [⟨globalId,key "String",.object stringCtor⟩,
  ⟨stringCtor,key "prototype",.object 13⟩]

def pushSite (i : ObjectId) : Lookup := ⟨i,key "push",.object pushId⟩

theorem pristine : (pushSite 1).Read initial.heap ∧
    RegExpMatch.Resolved initial.heap stringPath ∧
    RegExpMatch.Resolved initial.heap RegExpSubclass.symbolPath :=
  ⟨Lookup.read rfl,RegExpMatch.resolved rfl,RegExpMatch.resolved rfl⟩

structure Binding where
  strict : Bool
  log : ObjectId
  function : ObjectId
  replacement : Text

def receiver (strict : Bool) := bindThis strict globalId

theorem ordinary : receiver true = .undef ∧ receiver false = .object globalId ∧
    receiver true ≠ receiver false :=
  ⟨rfl,rfl,Strings.CallbackLog.distinct _⟩

def store (h : World) (log : ObjectId) (o : Object) : World :=
  {(h.setNode log o) with extra.issued := h.extra.issued+1}

def record (b : Binding) (h : World) (vs : List Objects.Value) : Option World := do
  let (a,t) ← rest h vs
  if (pushSite b.log).check t && (methodPath a).check t then
    let (j,u) ← rest t (receiver b.strict :: vs)
    let o ← u.node b.log
    let updated ← push o u.extra.issued (.object j)
    return store u b.log updated
  else none

structure Recorded (b : Binding) (h : World) (vs : List Objects.Value) (result : World) : Prop where
  copied : Spread.Expands Strings.CallbackLog.iterator vs ⟨.exhausted,[],vs⟩
  pushed : ∃ a t j u o updated, Rest h vs a t ∧ (pushSite b.log).Read t ∧ (methodPath a).Read t ∧
    Rest t (receiver b.strict :: vs) j u ∧ u.node b.log = some o ∧
    Pushed o u.extra.issued (.object j) updated ∧ result = store u b.log updated

theorem recorded (ok : record b h vs = some result) : Recorded b h vs result := by
  obtain ⟨⟨a,t⟩,fresh,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next got =>
    obtain ⟨yes,iter⟩ := Bool.and_eq_true_iff.mp got
    obtain ⟨⟨_,_⟩,row,tail⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,read,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨_,pushed,last⟩ := Assign.bind_some_iff.mp tail
    cases last
    exact ⟨Strings.CallbackLog.expanded _,a,t,_,_,_,_,packed fresh,Lookup.read yes,Lookup.read iter,
      packed row,read,Strings.CallbackLog.pushed pushed,rfl⟩
  next => cases more

end JsProof.Test262.RegExpSubclassCallback
