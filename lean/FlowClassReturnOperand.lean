import FlowClassReturnRead

/-! Evaluate property paths, typeof, ordinary prototype reads and ordinary
    instanceof without replacing the receiver or class registry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def prototype : JSVal → Task JSVal
  | .object id => (inspect fun s => s.env.h.node id).bind fun obj =>
    match obj.prototype with
    | some k => .done (.object k)
    | none => .done (.primitive .null)
  | _ => .blocked "expected an object"

def protoValue (s : State) : JSVal → Option JSVal
  | .object id => do
    let obj ← s.env.h.node id
    if let some k := obj.prototype then return .object k
    return .primitive .null
  | _ => none

theorem prototype_iff (v) : Observes (prototype v) (fun s => protoValue s v) := by
  cases v with
  | object id =>
    rw [prototype]
    apply Observes.bind (inspect_iff fun s => s.env.h.node id)
      (g := fun _ obj => do
        if let some k := obj.prototype then return Value.object k
        return Value.primitive .null)
    intro obj
    cases obj.prototype <;> exact value_iff _
  | _ =>
    intro s x t
    exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

def instanceTest (c : Installed) : JSVal → Task JSVal
  | .object id => (inspect fun s => s.instanceOf id c).bind fun hit =>
    .done (.primitive (.flag hit))
  | _ => .done (.primitive (.flag false))

def instanceValue (s : State) (c : Installed) : JSVal → Option JSVal
  | .object id => do return .primitive (.flag (← s.instanceOf id c))
  | _ => some (Value.primitive (.flag false))

theorem instance_iff (c v) :
    Observes (instanceTest c v) (fun s => instanceValue s c v) := by
  cases v with
  | object id =>
    rw [instanceTest]
    exact Observes.bind (inspect_iff fun s => s.instanceOf id c)
      (k := fun b => .done (Value.primitive (.flag b)))
      (g := fun _ b => some (Value.primitive (.flag b))) (fun _ => value_iff _)
  | _ => exact value_iff _

def operand : Derived.Operand → Task JSVal
  | .literal v => .done (.primitive v)
  | .path p => path p
  | .typeOf p => (path p).bind fun v => .read fun s => .done (stringValue (s.typeOf v))
  | .prototypeOf p => (path p).bind prototype
  | .instanceOf name target =>
    (inspect fun s => lookup target s.env.h.extra.classes).bind fun c =>
      (inspect fun s => s.read name).bind (instanceTest c)

theorem operand_iff (op : Derived.Operand) :
    Observes (operand op) (fun s => op.eval s) := by
  cases op with
  | literal => exact value_iff _
  | path p => exact path_iff p
  | typeOf p =>
    apply Observes.bind (path_iff p) (g := fun s v => some (stringValue (s.typeOf v)))
    intro v s x t
    rw [Runs.read_iff]
    exact value_iff _
  | prototypeOf p =>
    exact Observes.bind (path_iff p) (g := protoValue) prototype_iff
  | instanceOf name target =>
    apply Observes.bind (inspect_iff fun s => lookup target s.env.h.extra.classes)
      (g := fun s c => (s.read name).bind (instanceValue s c))
    intro c
    exact Observes.bind (inspect_iff fun s => s.read name) (g := fun s => instanceValue s c)
      (instance_iff c)

end JsProof.Test262.Classes.ReturnFlow
