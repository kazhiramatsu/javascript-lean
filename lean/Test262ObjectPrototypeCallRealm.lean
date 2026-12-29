import ObjectInvoke
import ObjectHasInstance
import ObjectTag
import ObjectDelete
import Test262EnumerateOwnFlagRead

/-! Ordinary Object construction and intrinsic method dispatch.
The interesting prototypes and methods are represented by separate
object IDs. Removing toString cannot reveal an inherited substitute
because Object.prototype itself has a null prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ObjectPrototypeCall
open Objects
open Assignments (ascii)
abbrev Store := Heap Unit
abbrev V := Objects.Value

def key (s : String) := Key.string (ascii s)
def slot (s : String) (i : ObjectId) : Key × Descriptor :=
  (key s,.data (.object i) true false true)

def base : Object := {properties := [slot "constructor" 1,slot "toString" 2,
  slot "valueOf" 3,slot "isPrototypeOf" 4]}

def world : Store :=
  let errorCtor : Object := {properties := [(key "prototype",.data (.object 6) false false false)]}
  ⟨[base,{}, {}, {}, {},errorCtor,{prototype := some 0}],()⟩

def realm : Boxing.Realm Unit := ⟨0,fun _ => none,fun _ _ _ => ()⟩

def lookup (h : Store) (i : ObjectId) (k : Key) (receiver : V) :=
  get EnumerateOwnFlag.hooks.call h i k receiver 4

def tags : Tagging.Operations Unit :=
  ⟨realm,⟨fun _ _ => false,fun _ _ => .ordinary⟩,fun _ _ => {},lookup⟩

def invoke : Store → ObjectId → V → List V → Option (Outcome Unit V)
  | h,2,x,[] => Tagging.run tags h x
  | h,3,x,[] => do
    let ⟨.normal i,t,[]⟩ ← Boxing.run realm h .valueOf x | none
    return (.normal (.object i),t)
  | h,4,x,[arg] => do
    let (.normal b,t) ← Lineage.isPrototypeOf realm h x arg | none
    return (.normal (.primitive (.flag b)),t)
  | _,_,_,_ => none

def ops : Invocation.Operations Unit :=
  ⟨realm,lookup,fun _ i => i == 2 || i == 3 || i == 4,invoke⟩

def errors : HasInstance.Ops Unit :=
  ⟨fun _ i => i == 5,fun _ _ => none,fun _ _ _ => none,
    fun h i => lookup h i (key "prototype") (.object i),
    fun h i parent => do return (.normal (← Lineage.contains h i parent),h)⟩

def tag : V := Tagging.surround (ascii "Object")
def afterDelete := world.setNode 0 (base.erase (key "toString"))
def caught : Store := (afterDelete.allocate {prototype := some 6}).2
def afterNew : Store := (world.allocate (Boxing.blank 0)).2

def Deleted : Prop :=
  Tagging.Describes tags world (.object 0) (.normal tag,world) ∧
  Invocation.Invoked ops world (.object 0) (key "toString") [] (.normal tag,world) ∧
  Deletion.Removed world 0 (key "toString") (.normal true,afterDelete) ∧
  Invocation.Retrieved ops afterDelete (.object 0) (key "toString") (.normal .undef,afterDelete) ∧
  Invocation.Invoked ops afterDelete (.object 0) (key "toString") [] (.typeError,afterDelete) ∧
  afterDelete.node 7 = none ∧
  HasInstance.ResultOf errors caught (.object 5) (.object 7) (.normal true,caught)

theorem deleted : Deleted :=
  ⟨Tagging.sound rfl,Invocation.invoke_iff.mp rfl,Deletion.remove_iff.mp rfl,
    Invocation.getV_iff.mp rfl,Invocation.invoke_iff.mp rfl,rfl,HasInstance.run_iff.mp rfl⟩

def Constructed : Prop :=
  Invocation.Retrieved ops world (.object 0) (key "constructor") (.normal (.object 1),world) ∧
  Boxing.Executes realm world .construct .undef ⟨.normal 7,afterNew,[]⟩ ∧
  world.node 7 = none ∧ afterNew.node 7 = some (Boxing.blank 0) ∧
  Invocation.Retrieved ops afterNew (.object 7) (key "constructor") (.normal (.object 1),afterNew) ∧
  Invocation.Invoked ops afterNew (.object 0) (key "isPrototypeOf") [.object 7]
    (.normal (.primitive (.flag true)),afterNew) ∧
  Tagging.Describes tags afterNew (.object 7) (.normal tag,afterNew) ∧
  Invocation.Invoked ops afterNew (.object 7) (key "toString") [] (.normal tag,afterNew) ∧
  Invocation.Invoked ops afterNew (.object 7) (key "valueOf") [] (.normal (.object 7),afterNew)

theorem constructed : Constructed :=
  ⟨Invocation.getV_iff.mp rfl,Boxing.run_iff.mp rfl,rfl,rfl,Invocation.getV_iff.mp rfl,
    Invocation.invoke_iff.mp rfl,Tagging.sound rfl,Invocation.invoke_iff.mp rfl,
    Invocation.invoke_iff.mp rfl⟩

end JsProof.Test262.ObjectPrototypeCall
