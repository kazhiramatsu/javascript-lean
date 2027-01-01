import JPreservationPropertyCurrent
import JSiteDataAccessQuery
import JSourceAccessFrame

/-! Global identifier resolution for ordinary data properties. Keep
    the descriptor flags and the strictness of the script independent.
    This includes configurable eval bindings and nonconfigurable
    Script bindings. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

structure Named (st : E .t_state) (name : Text) (v : Objects.Value)
    (w e c : Bool) : Prop where
  table : Property.Table st
  text : Text.Representable name
  value : Typed.Invariant.Value st.val (.val v)
  field : Property.readOwn st.val Property.root.val (.string name) = some (.data v w e c)

theorem Named.present (h : Named st name v w e c) :
    Property.Present st Property.root (HeapReplay.key h.text.1) (.data v w e c) := by
  obtain ⟨o,tag,m,heap,slots,_⟩ := h.table.heap
  have field := h.field
  unfold Property.readOwn at field
  rw [heap.found] at field
  exact slots.present heap h.text.1 h.table.state field

theorem Named.binding (h : Named st name v w e c) :
    Property.BoundTo st globalEnv (units name) Property.root false :=
  Property.root_binding h.table.state ⟨name,rfl,h.text⟩

theorem Named.context (h : Named st name v w e c) (mode : Bool) :
    Typed.Invariant.Context st.val (Global.entry mode).val := by
  have chain : Chain st.val rootLex := by
    refine ⟨initial_chain.list,initial_chain.unique,initial_chain.last,?_⟩
    intro k contains
    change k ∈ [globalEnv] at contains
    rw [List.mem_singleton] at contains
    rw [contains]
    exact h.binding.place.live
  have receiver := h.table.context.receiver
  change Typed.Invariant.Value st.val ((Global.entry false).val.atN 2) at receiver
  rw [Global.entry,Typed.Invariant.projection (b:=Branch.bit false) (v:=false) rfl] at receiver
  rw [Global.entry,Typed.Invariant.projection (b:=Branch.bit mode) (v:=mode) rfl]
  exact .mk mode chain chain ⟨[],rfl⟩ receiver

theorem Named.resolve (h : Named st name v w e c) (mode : Bool) :
    Local.Resolution cfg st (Global.entry mode) (units name) mode globalEnv := by
  refine ⟨h.context mode,Local.root_mode mode,?_⟩
  rw [Global.entry,Typed.Invariant.projection (b:=Branch.bit mode) (v:=mode) rfl]
  exact .hit h.binding.place (h.binding.ask (h.present.has h.table.readable))

theorem Named.read (h : Named st name v w e c) (cfg : Input) (mode : Bool) :
    Local.Evaluation cfg st (Global.entry mode) (Local.identifier (units name)) st (.val v) := by
  have res := h.resolve (cfg:=cfg) mode
  have src := Local.identifier_source res.place.name
  have typed := Local.identifier_typed res.place.name
  have query := h.binding.read_data (key:=HeapReplay.key h.text.1) (cfg:=cfg)
    (cx:=Global.entry mode) h.present h.table.readable h.value mode
  exact ⟨h.table.state,res.context,src,typed,h.table.state,.refl _,h.value,
    res.response.fetch src typed h.table.state (.reference (res.place.valid mode)) query⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.present
#print axioms JsProof.JSCert.Source.Named.binding
#print axioms JsProof.JSCert.Source.Named.context
#print axioms JsProof.JSCert.Source.Named.resolve
#print axioms JsProof.JSCert.Source.Named.read
