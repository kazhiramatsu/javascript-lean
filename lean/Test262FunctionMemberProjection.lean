import Test262FunctionMemberOrigin

/-! Separate ordinary reads of a data method from accessor identity.
Reading the descriptor never invokes the getter. The newly created
descriptor object lies outside the preexisting receiver heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionMetadata
open Objects
open FunctionSurface (read call)

inductive Channel where
  | direct | getter | setter
  deriving Lean.ToExpr

def Channel.field : Channel → Key
  | .direct => key "value"
  | .getter => key "get"
  | .setter => key "set"

def via (s : Heap Unit) (owner : ObjectId) (k : Key) (ch : Channel) : Option JSVal := do
  match ch with
  | .direct => read s owner k
  | _ =>
    let (j,m) ← FunctionStorage.capture s owner k
    read m j ch.field

def Via (s : Heap Unit) (owner : ObjectId) (k : Key) (ch : Channel) (v : JSVal) : Prop :=
  match ch with
  | .direct => Get call s owner k (.object owner) 4 (.normal v,s)
  | _ => ∃ j m, FunctionStorage.Captured s owner k j m ∧
      Get call m j ch.field (.object j) 4 (.normal v,m)

theorem accessed {s owner k ch v} (ok : via s owner k ch = some v) :
    Via s owner k ch v := by
  cases ch with
  | direct => exact FunctionSurface.read_get ok
  | getter | setter =>
    obtain ⟨⟨j,m⟩,saved,got⟩ := Assign.bind_some_iff.mp ok
    exact ⟨j,m,FunctionStorage.captured saved,FunctionSurface.read_get got⟩

def titleAt (s : Heap Unit) (owner : ObjectId) (k : Key) (ch : Channel) : Option JSVal := do
  let .object id ← via s owner k ch | none
  read s id (key "name")

theorem reads_title {s owner k ch v} (ok : titleAt s owner k ch = some v) :
    ∃ i, Via s owner k ch (.object i) ∧
      Get call s i (key "name") (.object i) 4 (.normal v,s) := by
  obtain ⟨w,access,r⟩ := Assign.bind_some_iff.mp ok
  cases w with
  | object i => exact ⟨i,accessed access,FunctionSurface.read_get r⟩
  | _ => cases r

end JsProof.Test262.FunctionMetadata
