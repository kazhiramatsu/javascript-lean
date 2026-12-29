import ObjectEnumerateOrdinary
import ObjectAssignBox
import Test262DescriptorMirrorImage
import Test262DynamicMetadata

/-! A fresh Script realm with replaceable global Object and static
methods. The identities of the genuine methods are kept separately
from the mutable bindings used at each call site. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerationIntrinsic
open Objects
open DescriptorScripts (root V)
open DynamicFunction (globalId)
open BoundInvocation (key)

inductive Method where
  | keys | entries | values | descriptors | descriptor
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .keys => "keys"
  | .entries => "entries"
  | .values => "values"
  | .descriptors => "getOwnPropertyDescriptors"
  | .descriptor => "getOwnPropertyDescriptor"

def Method.index : Method → ObjectId
  | .keys => globalId + 2
  | .entries => globalId + 3
  | .values => globalId + 4
  | .descriptors => globalId + 5
  | .descriptor => globalId + 6

def Method.definition (m : Method) : Properties.Method :=
  ⟨["Object"],m.name,m.name,if m == .descriptor then 2 else 1⟩

theorem method_binds (m : Method) : Constructors.Binds (Properties.standard "Object")
    ["Object",m.name] m.definition := by
  apply Constructors.lookup_iff.mp
  cases m <;> rfl

def Method.entry (m : Method) :=
  (key m.name,(Properties.Site.mk m.definition .method).descriptor m.index)

def original := globalId + 1
def fake := globalId + 7

inductive Failure where
  | range | test
  deriving Repr, DecidableEq, Lean.ToExpr

def Failure.ctor : Failure → ObjectId
  | .range => globalId + 8
  | .test => globalId + 10

def Failure.proto (e : Failure) := e.ctor + 1

structure Thrower where
  error : Failure
  message : Values.Text
  deriving Repr, Lean.ToExpr

structure Effect where
  function : ObjectId
  receiver : V
  args : List V

structure State where
  callbacks : List (ObjectId × Thrower) := []
  calls : List Effect := []
  arrays : List ObjectId := []

abbrev World := Heap State

def standard : Object :=
  {prototype := some FunctionGate.proto,properties :=
    [Method.keys.entry,Method.entries.entry,Method.values.entry,
     Method.descriptors.entry,Method.descriptor.entry]}

def globalNode : Object :=
  {prototype := some root,properties := [(key "Object",.data (.object original) true false true)]}

def fn : Object := {prototype := some FunctionGate.proto}

def errorPrototype (e : Failure) : Object :=
  {prototype := some root,properties := [(key "constructor",.data (.object e.ctor) true false true)]}

def initial : World :=
  let prior := DynamicFunction.base.nodes ++ [({} : Object),({} : Object)]
  ⟨prior ++ [globalNode,standard,fn,fn,fn,fn,fn,fn,
    fn,errorPrototype .range,fn,errorPrototype .test],{}⟩

theorem global : initial.node globalId = some globalNode ∧ initial.node original = some standard :=
  ⟨rfl,rfl⟩

theorem installed (m : Method) :
    standard.own (key m.name) = some (.data (.object m.index) true false true) ∧
    initial.node m.index = some fn ∧ m.index ≠ fake := by
  cases m <;> exact ⟨rfl,rfl,by decide⟩

def errorObject (b : Thrower) : Object :=
  {prototype := some b.error.proto,properties :=
    [(key "message",.data (.primitive (.text b.message)) true (b.error == .test) true)]}

def invoke : Calls State := fun i receiver args h =>
  let t := {h with extra := {h.extra with calls := ⟨i,receiver,args⟩ :: h.extra.calls}}
  match t.extra.callbacks.lookup i with
  | none => (.typeError,t)
  | some b =>
    let (j,out) := t.allocate (errorObject b)
    (.throwValue (.object j),out)

theorem logged (h : World) (i : ObjectId) (receiver : V) (args : List V) :
    (invoke i receiver args h).2.extra.calls = ⟨i,receiver,args⟩ :: h.extra.calls := by
  dsimp only [invoke]
  split <;> rfl

def factory : Arrays.Factory State :=
  ⟨some root,fun i s => {s with arrays := i :: s.arrays}⟩

def box : Assign.Boxing State := Assign.freshBox (fun _ => some root) (fun s _ _ => s)

def ops : Objects.Enumerate.Ops State := Objects.Enumerate.ordinary factory invoke box

end JsProof.Test262.EnumerationIntrinsic
