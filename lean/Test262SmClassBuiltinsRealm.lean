import Test262SmClassBuiltinsRequests
import Test262SmSuperSpreadArray
import ObjectHasInstanceWalk
import ObjectIsArray

/-!
Each intrinsic is represented in a local heap with distinct class and instance chains. The native constructor projection receives the exact argument list and dispatches through newTarget.prototype. Prototype allocations remain fresh across all three subclasses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

open GeneratorMeta (fn link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmSuperDispatch (Form Plan Invoked forwards)

def hasInstance : Key := .symbol Symbols.Constant.hasInstance.id
def hook := (hasInstance,Descriptor.data (.object 4) false false false)

-- Heap names 0 and 1 designate the selected intrinsic and its prototype.
-- Indexed steps only query prototype, @@hasInstance, prop and called.
-- Array, String and TypedArray use the ordinary named-property path at
-- these last two non-index keys.
def parents : Layout → Option Nat
  | .object => none
  | .family => some 6
  | _ => some 5

def ctorParent : Layout → Nat
  | .function => 1
  | .family => 2
  | _ => 3

def root (l : Layout) : Object :=
  {prototype:=parents l,properties:=if l = .function then [hook] else []}

def realm (l : Layout) : Store :=
  ⟨[{prototype:=some (ctorParent l),properties:=[link 1 false]},root l,
     {prototype:=some 3},{prototype:=some (if l = .object then 1 else 5),properties:=[hook]},
     {prototype:=some (if l = .function then 1 else 3)}, {},{prototype:=some 5},{},{}],()⟩

def base : ClassDefinition.Parent := ⟨0,some 1⟩
def declared (l : Layout) := TargetSuper.fresh base "sub" 0 (realm l)
def raw (l : Layout) := ((declared l).allocate {prototype:=some 9}).2
def marked (l : Layout) : Store :=
  ⟨(realm l).nodes ++ [TargetSuper.proto (some 1) 10,TargetSuper.constructor "sub" 0 0 9,
    {prototype:=some 9,properties:=[(key "called",.fresh (flag true))]}],()⟩
def left (l : Layout) := TargetSuper.fresh base "sub1" 0 (marked l)
def right (l : Layout) := TargetSuper.fresh base "sub2" 0 (left l)
def tag (ctor : Nat) (v : String) :=
  (TargetSuper.proto (some 1) ctor).put (key "prop") (.fresh (str v))
def wrote (l : Layout) := (right l).setNode 12 (tag 13 "A")
def tagged (l : Layout) : Store :=
  ⟨(marked l).nodes ++ [tag 13 "A",TargetSuper.constructor "sub1" 0 0 12,
    tag 15 "B",TargetSuper.constructor "sub2" 0 0 14],()⟩
def first (l : Layout) := ((tagged l).allocate {prototype:=some 12}).2
def last (l : Layout) := ((first l).allocate {prototype:=some 14}).2

def Derives (h : Store) (name : String) (i : Nat) (t : Store) :=
  TargetSuper.extendsFrom h 0 1 ∧ t = TargetSuper.fresh base name 0 h ∧
    h.node i = none ∧ h.node (i+1) = none ∧
    t.node i = some (TargetSuper.proto (some 1) (i+1)) ∧
    t.node (i+1) = some (TargetSuper.constructor name 0 0 i)

theorem derives {h : Store} (name : String)
    (ok : TargetSuper.inherited h 0 = some (.normal (.object 1),h)) :
    Derives h name h.nodes.length (TargetSuper.fresh base name 0 h) := by
  obtain ⟨a,b,c,d,_⟩ := TargetSuper.materialized base name 0 h
  exact ⟨TargetSuper.heritage ok,rfl,a,b,c,d⟩

def build : TargetSuper.Build := fun h f _ n => do
  guard (f = 0)
  let .object p ← Indexed.read h n (key "prototype") | none
  pure (h.allocate {prototype:=some p})

def plan (active : Nat) : Plan := ⟨active,fun f => if f = 0 then some true else none,build⟩

structure Made (j : Job) (form : Form) (h : Store) (n i : Nat) (t : Store) : Prop where
  prototype : Get deny h n (key "prototype") (.object n) h.nodes.length (.normal (.object (n-1)),h)
  request : Initiated i (n-1) j j.values
  dispatch : Invoked (plan n) form j.values n ⟨h,none⟩
    (.normal i,⟨t,SmSuperDispatch.binding form i⟩)
  fresh : h.node i = none
  result : t.node i = some {prototype:=some (n-1)}

theorem created (j : Job) : Made j .explicit (declared j.shape) 10 11 (raw j.shape) :=
  ⟨get_iff.mpr rfl,initiates _ _ _,
    forwards ⟨TargetSuper.constructor "sub" 0 0 9,rfl,rfl,rfl⟩ rfl .explicit,rfl,rfl⟩

theorem older (j : Job) : Made j .implicit (tagged j.shape) 13 16 (first j.shape) :=
  ⟨get_iff.mpr rfl,initiates _ _ _,
    forwards ⟨TargetSuper.constructor "sub1" 0 0 12,rfl,rfl,rfl⟩ rfl .implicit,rfl,rfl⟩

theorem newer (j : Job) : Made j .implicit (first j.shape) 15 17 (last j.shape) :=
  ⟨get_iff.mpr rfl,initiates _ _ _,
    forwards ⟨TargetSuper.constructor "sub2" 0 0 14,rfl,rfl,rfl⟩ rfl .implicit,rfl,rfl⟩

end JsProof.Test262.SmClassBuiltins
