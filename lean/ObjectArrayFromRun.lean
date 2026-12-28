import ObjectArrayFrom

/-!
A bounded executable interpreter. Keep all state changes after a
getter, a call, a failed write or IteratorClose. Only a stop frame can
produce a checked result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace ArrayFrom
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
variable {S : Type}


def call (ops : Ops S) (h : Heap S) (self : Value) (args : List Value) :
    Value → Outcome S Value
  | .object i => if ops.hooks.callable h i then ops.hooks.call i self args h else (.typeError,h)
  | _ => (.typeError,h)

def invoke (ops : Ops S) (h : Heap S) : {α : Type} → Operation α → Option (Outcome S α)
  | _,.get i k => get ops.hooks.call h i k (.object i) h.nodes.length
  | _,.call fn self args => some (call ops h self args fn)
  | _,.capture i => direct ops.hooks h i
  | _,.construct c size => ops.construct h c size
  | _,.length i => ops.length h i
  | _,.define i n v => ops.define h i n v
  | _,.finish i n => ops.finish h i n

def resume {α : Type} (ok : α → Frame) (bad : Reason → Frame) : Completion α → Frame
  | .normal v => ok v
  | .throwValue e => bad (.thrown e)
  | .typeError => bad .typeError

def perform (ops : Ops S) (h : Heap S) : Action → Option (Frame × Heap S)
  | .blocked => none
  | .jump q => some (q,h)
  | .perform op ok bad => do
    let (status,t) ← invoke ops h op
    return (resume ok bad status,t)
  | .pull r go => do
    let (move,t) ← step ops.hooks true r h
    return (go move,t)
  | .close i site err => do
    let (exit,t) ← Assignment.Closing.close ops.hooks h i err.completion
    return (.stop site exit,t)

def tick (ctx : Context) (ops : Ops S) (h : Heap S) (p : Frame) :=
  perform ops h (action ctx ops h p)

structure End (S : Type) where
  phase : Phase
  status : Completion Value
  heap : Heap S

def stopped : Frame → Option (Phase × Completion Value)
  | .stop site result => some (site,result)
  | _ => none

def run (ctx : Context) (ops : Ops S) : Nat → Heap S → Frame → Option (End S)
  | 0,_,_ => none
  | fuel+1,h,p =>
    match stopped p with
    | some (site,exit) => some ⟨site,exit,h⟩
    | none => do
      let (q,t) ← tick ctx ops h p
      run ctx ops fuel t q

end ArrayFrom

end JsProof.Objects.Iteration
