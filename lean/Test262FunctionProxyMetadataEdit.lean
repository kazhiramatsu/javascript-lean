import Test262FunctionProxyMetadataObserve

/-! Only value descriptors are admitted for edits. Replacement of the same property preserves its unmentioned attributes in the actual heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def Changed (h t : Store) (i : Nat) (k : Key) (v : V) :=
  let (id,g) := h.allocate (FunctionSurface.attributes 0 v none)
  ∃ (d : Objects.Properties.Fields) (m : Store) (before after : Object),
     Objects.Properties.toDescriptor FunctionSurface.hooks g 4
    (.object id) = some (Objects.Completion.normal d,m) ∧ d.valid = true ∧ m.node i = some before ∧
    Objects.Properties.Applied before k d after ∧ t.node i = some after ∧ t = m.setNode i after

def step (f : Frame) : Action → Option Frame
  | .edit field v => do
    let h ← FunctionSurface.define 0 f.heap f.target field.key (.primitive v)
    return {f with heap := h}
  | .renew => some (replacement f)
  | .rebind => applyBind f
  | .assertion b field v => do
    let i ← subject f b
    let h ← inspect FunctionSurface.call f.heap i field.key v
    return {f with heap := h}

inductive Step (f : Frame) : Action → Frame → Prop where
  | edit {field : Slot} : Changed f.heap h f.target field.key (.primitive v) →
      Step f (.edit field v) {f with heap:=h}
  | renew : Step f .renew (replacement f)
  | rebind : Rebound f t → Step f .rebind t
  | assertion {field : Slot} : subject f b = some i →
      Get FunctionSurface.call f.heap i field.key (.object i) 4 (.normal (.primitive v),h) →
      Step f (.assertion b field v) {f with heap:=h}

end JsProof.Test262.FunctionProxyMetadata
