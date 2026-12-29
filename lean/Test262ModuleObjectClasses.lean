import Test262ModuleObjectForward
import Test262ClassPrivate
import ObjectClassDefine

/-!
The initialized name of an anonymous default export is a configurable
own property of the constructor. A static initializer reads that name
with the constructor as receiver, assigns the surrounding variable and
then defines the public field. Private addresses use both the class's
identity and the closed-over outer receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.ModuleObject
open Objects
open GeneratorMeta (ascii key)

open Values

namespace DefaultClass
open ClassDefinition (Defined creates)
def name := key "name"
def field := key "f"
def label := ascii "default"
def value := Objects.Value.primitive (.text label)
def property := Descriptor.data value false false true
def result := Descriptor.data value true true true

def initial : Heap (Option Objects.Value) := {nodes := [{}], extra := none}
def named := initial.setNode 0 (({} : Object).put name property)
def assigned : Heap (Option Objects.Value) := {named with extra := some value}
def completed := assigned.setNode 0 ((({} : Object).put name property).put field result)

theorem named_first : Defined initial 0 name property named := by
  exact creates (o := {}) rfl rfl rfl

theorem initializer (call : Calls (Option Objects.Value)) :
    Get call named 0 name (.object 0) 1 (.normal value,named) := named_first.get call _ 0

theorem installed : Defined assigned 0 field result completed := by
  exact creates (o := ({} : Object).put name property) rfl rfl rfl

theorem observed (call : Calls (Option Objects.Value)) :
    completed.extra = some value ∧
    Get call completed 0 field (.object 0) 1 (.normal value,completed) ∧
    (completed.node 0).bind (·.own name) = some property :=
  ⟨rfl,installed.get call _ 0,rfl⟩

def run (call : Calls (Option Objects.Value)) := do
  let (.normal (.object id),h) ← ClassDefinition.install initial 0 name property | none
  let (.normal x,t) ← get call h id name (.object id) 1 | none
  let (.normal _,u) ← ClassDefinition.install {t with extra := some x} id field
    (.data x true true true) | none
  return u

theorem ran (call : Calls (Option Objects.Value)) : run call = some completed := by
  unfold run
  rw [ClassDefinition.install_iff.mpr named_first]
  simp only [Option.bind_eq_bind,Option.bind_some,get_iff.mp (initializer call)]
  change (ClassDefinition.install assigned 0 field result >>= _) = _
  rw [ClassDefinition.install_iff.mpr installed]
  rfl

end DefaultClass

namespace Capture
open Classes (Address Store privateRead putSlot findSlot)

def noGetters : Classes.Apply := fun _ _ _ _ => none
def noCalls : Calls Classes.Memory := fun _ _ _ h => (.typeError,h)
def method (name : String) (fn : ObjectId) :=
  ({} : Object).put (key name) (ClassDefinition.method fn)

-- Constructor 0, prototype 1, method 2, instance 3.
def outer : Store := {nodes := [{},method "f" 2,{}, {prototype := some 1}],extra := {}}
def address (label : String) : Address := ⟨3,0,label⟩
def initialized (label : String) (x : Datum) := putSlot outer (address label) (.field x)

-- The class expression allocates a second constructor/prototype pair.
-- The method body retains the environment of its defining outer call.
structure Closure where
  self : ObjectId
  owner : ObjectId
  label : String
  deriving Repr, DecidableEq

def inner (h : Store) : Store :=
  {h with nodes := h.nodes ++ [{},method "g" 6,{}, {prototype := some 5}]}

def capture (receiver : ObjectId) (label : String) : Closure := ⟨receiver,0,label⟩
def invoke (h : Store) (c : Closure) (_this : ObjectId) :=
  privateRead noGetters h ⟨c.self,c.owner,c.label⟩

theorem install (label) (x) :
    Classes.install outer (address label) (.field x) = (.normal (),initialized label x) := rfl

theorem lookup_outer (label) (x) :
    Get noCalls (initialized label x) 3 (key "f") (.object 3) 2
      (.normal (.object 2), initialized label x) := get_iff.mpr rfl

theorem lookup_inner (label) (x) :
    let h := inner (initialized label x)
    Get noCalls h 7 (key "g") (.object 7) 2 (.normal (.object 6),h) :=
  get_iff.mpr rfl

theorem retained (label) (x) :
    findSlot (inner (initialized label x)) (address label) = some (.field x) :=
  Classes.find_put outer _ _

theorem closes_over (label) (x) (receiver) :
    let h := inner (initialized label x)
    invoke h (capture 3 label) receiver = some (.normal x,h) := by
  change privateRead noGetters _ (address label) = _
  rw [privateRead,retained]

theorem no_inner_brand (label) (x) :
    let h := inner (initialized label x)
    invoke h (capture 7 label) 7 = some (.typeError,h) := by
  have different : (⟨7,0,label⟩ : Address) ≠ address label := fun eq =>
    (by decide : 7 ≠ (3 : Nat)) (congrArg Address.receiver eq)
  have absent : findSlot (inner (initialized label x)) ⟨7,0,label⟩ = none :=
    Classes.find_other outer different (.field x)
  change privateRead noGetters _ ⟨7,0,label⟩ = _
  rw [privateRead,absent]

def run (label : String) (x : Datum) : Option Classes.Computed := do
  let (.normal _,h) := Classes.install outer (address label) (.field x) | none
  let (.normal (.object 2),t) ← get noCalls h 3 (key "f") (.object 3) 2 | none
  let c := capture 3 label
  let (.normal (.object 6),u) ← get noCalls (inner t) 7 (key "g") (.object 7) 2 | none
  invoke u c 7

theorem ran (label) (x) : run label x = some (.normal x,inner (initialized label x)) := by
  unfold run
  rw [install]
  simp only [get_iff.mp (lookup_outer label x),get_iff.mp (lookup_inner label x),
    Option.bind_eq_bind,Option.bind_some]
  exact closes_over label x 7

end Capture
end JsProof.Test262.ModuleObject
