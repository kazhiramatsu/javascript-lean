import Test262StringGate

/-! isConstructor.js passes String as the newTarget of an empty
ordinary function. The result inherits String.prototype and has no
[[StringData]]. Only the ordinary target runs its body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringIntrinsic
open Objects
open Strings.Factory (declare enter Entered)
open StringCreation (initial)
open StringScripts (World getter)
open StringFactory (keys)

def start := declare keys 0 initial
def empty := Arrays.build (some 1) 0 []
def args := start.2.2.allocate empty
def result := args.2.allocate (Strings.Factory.instanceNode 13)
def after := result.2

def projection : Constructors.Callable := .ordinary

theorem gate :
    Constructors.isConstructor projection = StringGate.supported .construct .function ∧
    Constructors.reflectConstructGate (PrimitiveConstruct.capability .emptyFunction)
      projection = .proceed := ⟨rfl,rfl⟩

structure Probed : Prop where
  source : StringGate.Produced .intrinsic ⟨.function,.object 35,initial⟩
  callable : StringGate.Callable .function
  target : PrimitiveConstruct.HasConstruct .emptyFunction
  present : start.2.2.node start.1 = some (Strings.Factory.functionNode keys start.2.1)
  newTarget : StringGate.Constructible .function
  permission : Constructors.reflectConstructGate (PrimitiveConstruct.capability .emptyFunction)
      projection = .proceed
  list : PrimitiveConstruct.EmptyArguments
  actualList : Arrays.literal (some 1) [] = some empty ∧
    Get getter args.2 args.1 Assign.lengthKey (.object args.1) 3
      (.normal (.primitive (.number (.ofNat 0))),args.2)
  emptyBody : Entered getter keys args.2 35 result.1 after
  fresh : args.2.node result.1 = none
  inherits : Reach after result.1 13
  noSlot : StringMutation.stringSlot after result.1 = false
  preserved : Get getter after 36 (PrimitiveHome.key "String") (.object 36) 3
      (.normal (.object 35),after)

theorem probed : Probed := by
  have chain : Lineage.contains after result.1 13 = some true := rfl
  exact ⟨.intrinsic StringCreation.linkage.1,.string,.empty,
    (Strings.Factory.linked (keys:=keys) (root:=0) (h:=initial) rfl).2.2.1,.string,
    gate.2,PrimitiveConstruct.empty_arguments,⟨rfl,get_iff.mpr rfl⟩,
    Strings.Factory.enter_iff.mp rfl,rfl,(Lineage.contains_iff chain).mp rfl,rfl,
    get_iff.mpr rfl⟩

theorem inheritance_without_slot :
    Lineage.isPrototypeOf StringCreation.boxes after (.object 13) (.object result.1) =
      some (.normal true,after) ∧ StringMutation.stringSlot after result.1 = false :=
  ⟨rfl,probed.noSlot⟩

end JsProof.Test262.StringIntrinsic
