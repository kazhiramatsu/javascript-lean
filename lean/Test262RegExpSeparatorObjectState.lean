import Test262RegExpNumberSplitRead
import ObjectStringSplitOrder
import ObjectLineage

/-! A fresh separator object with a data method. The body contains
a literal that is allocated only when the method runs. The fresh
TypeError realm includes the inherited @@hasInstance method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
namespace JsProof.Test262.RegExpSeparatorObject
open Objects
open StringScripts (State World getter proto)
open PrimitiveHome (key)
open Conversion (toStringKey valueOfKey)
open RegExpIterator (functionPrototype globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpNumberSplit (loan Borrowed borrowed receiver)
open RegExpTextSeparator (Source make Created created methodId)

def hasInstance := RegExpNumberSplit.initial.nodes.length
def errBase := hasInstance + 1
def errProto := errBase + 1
def errParent := errProto + 1
def errCtor := errParent + 1
def instanceKey := Key.symbol Symbols.Constant.hasInstance.id

def initial : World :=
  let h := RegExpNumberSplit.initial
  let f := ((h.node functionPrototype).getD {}).put instanceKey
    (.data (.object hasInstance) false false false)
  let root := ((h.node globalId).getD {}).put (key "TypeError") (BoxedBrand.link errCtor)
  let c := (h.node StringMatchIterator.ctor).getD {}
  let t := ((h.setNode functionPrototype f).setNode globalId root).setNode
    StringMatchIterator.ctor {c with prototype := some functionPrototype}
  {t with nodes := t.nodes ++ [proto functionPrototype,proto 0,proto errBase,
    RegExpNumberSplit.intrinsic errBase,
    {RegExpNumberSplit.intrinsic errProto with prototype := some errParent}]}

def owner := initial.nodes.length
def fn := owner+1
def sep := Objects.Value.object owner
def hook := Objects.Value.object fn

def base := proto 0
def body := proto functionPrototype
def holder := base.put toStringKey (.fresh hook)
def built := ((initial.allocate base).2.allocate body).2.setNode owner holder

theorem allocated : initial.node owner = none ∧
    initial.allocate base = (owner,(initial.allocate base).2) ∧
    (initial.allocate base).2.node fn = none ∧
    (initial.allocate base).2.allocate body = (fn,((initial.allocate base).2.allocate body).2) ∧
    built.node owner = some holder ∧ built.node fn = some body :=
  ⟨initial.allocate_fresh base,rfl,((initial.allocate base).2.allocate_fresh body),rfl,rfl,rfl⟩

def assigned := (loan built).getD built
def fresh := assigned.nodes.length
def after := (assigned.allocate StringFlags.literal).2

theorem ready (n : Values.Number) :
    Borrowed built assigned ∧
    Get getter assigned 10 StringSplit.splitKey (receiver n) 3
      (.normal (.object methodId),assigned) ∧
    Get getter assigned owner toStringKey sep 3 (.normal hook,assigned) ∧
    Get getter after owner valueOfKey sep 3 (.normal (.object 2),after) :=
  ⟨borrowed rfl,RegExpNumberSplit.called rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

structure Method where
  source : Source
  throws : Bool
  deriving Lean.ToExpr

def Method.result (m : Method) (i : ObjectId) : Objects.Completion Objects.Value :=
  if m.throws then .throwValue (.object i) else .normal (.object i)

def invoke (m : Method) (h : World) : Option (Outcome State Objects.Value) := do
  let (_,i,r) ← make m.source h
  return (m.result i,r.heap)

theorem invoked (ok : invoke m h = some (answer,u)) :
    ∃ p i r, Created m.source h p i r ∧ answer = m.result i ∧ u = r.heap := by
  obtain ⟨⟨p,i,r⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
  cases tail
  exact ⟨p,i,r,created hit,rfl,rfl⟩

def call (m : Method) (h : World) (f self : Objects.Value) (args : List Objects.Value) :=
  if f = hook then
    if self = sep ∧ args = [] then invoke m h else none
  else StringScripts.call h f self args

def ops (m : Method) : Strings.Ops State :=
  {StringScripts.operations with
    conversion.callable := fun h f => decide (f = hook) || StringScripts.callable h f
    conversion.call := call m}

def protocol (m : Method) : Strings.Protocol.Ops State :=
  {StringSplit.dispatch with strings := ops m}

def gate (n : Values.Number) := Strings.Protocol.Input.mk .split (receiver n) sep .undef

theorem dispatched (m : Method) (n : Values.Number) :
    Strings.Protocol.Executed .es2025 (protocol m) (gate n) assigned (.normal none,assigned) :=
  Strings.Protocol.run_iff.mp rfl

end JsProof.Test262.RegExpSeparatorObject
