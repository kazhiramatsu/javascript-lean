import FlowClassArrayBrand

/-! Allocation and observable prototype reads precede IsArray. Neither
    the instance prototype nor handler properties supply an array brand. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IsArrayScripts.BrandFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def allocate (obj : Object) : Code ObjectId :=
  heap.embed (emit fun h => h.allocate obj)

def object (obj : Object) : Code V := (allocate obj).bind fun i => .done (.object i)

def prototypeKey : Key := .string (Assignments.ascii "prototype")

def routine : Code V :=
  (allocate (ordinary [])).bind fun proto => object
    {prototype := some ArrayScripts.functionProto,
     properties := [(prototypeKey,.data (.object proto) true false false)]}

def instanceObject : Code V :=
  .read fun s => fetch (ArrayScripts.lookup s.realm "Con") fun
  | .object fn => fetch (s.realm.node fn) fun o => fetch (o.own prototypeKey) fun
    | .data (.object proto) .. => object {prototype := some proto}
    | _ => .blocked "missing instance prototype"
  | _ => .blocked "constructor base"

theorem instance_effect (s) : effect instanceObject s = childInstance s := by
  rw [instanceObject,effect,childInstance]
  apply Reads.visit
  intro v
  cases v with
  | object =>
    apply Reads.visit
    intro o
    apply Reads.visit
    intro d
    rcases d with ⟨(_|_|_),_⟩|_ <;> rfl
  | _ => rfl

def input : Input → Code V
  | .base b => heap.embed (ArrayScripts.ArrayFlow.base b)
  | .object fields => object (ordinary fields)
  | .variableRef name => .read fun s => fetch (ArrayScripts.lookup s.realm name) .done
  | .handleProxy => .read fun s => fetch s.handle fun id => .done (.object id)
  | .child => instanceObject
  | .other .math => .read fun s => .done (.object s.math)
  | .other .json => .read fun s => .done (.object s.json)
  | .other .global => .read fun s => .done (.object s.global)
  | .other .function => routine
  | .other _ => object {}

theorem input_effect (arg s) : effect (input arg) s = arg.eval s := by
  cases arg with
  | base b =>
    rw [input,Flow.Linear.Cell.embedded,ArrayScripts.ArrayFlow.base_effect]
    rfl
  | variableRef name =>
    rw [input,effect,Input.eval]
    cases ArrayScripts.lookup s.realm name <;> rfl
  | handleProxy =>
    rw [input,effect,Input.eval]
    cases s.handle <;> rfl
  | child => exact instance_effect s
  | other k => cases k <;> rfl
  | _ => rfl

def prototype : Code Unit :=
  .read fun s => fetch (ArrayScripts.lookup s.realm "Con") fun
  | .object fn => fetch (ArrayScripts.lookup s.realm "proto") fun
    | .object proto => fetch (s.realm.node fn) fun o =>
        fetch (o.replacement prototypeKey (.object proto)) fun d =>
          .write {s with realm := s.realm.setNode fn (o.put prototypeKey d)} (.done ())
    | _ => .blocked "invalid prototype"
  | _ => .blocked "constructor base"

theorem prototype_effect (s) : effect prototype s = (setPrototype s).map receipt := by
  rw [prototype,effect,setPrototype]
  apply found
  intro f
  cases f with
  | object =>
    apply found
    intro p
    cases p with
    | object =>
      apply found
      intro o
      apply found
      intros
      rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.IsArrayScripts.BrandFlow
