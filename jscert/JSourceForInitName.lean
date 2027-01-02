import JSourceForInitList
import JSourceNamedRoot
import JSourceAbruptGetter

/-! Identifier resolution in a root lexical environment with an independently chosen this value. A preinstalled property supplies an actual binding. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


open Typed.Invariant.Script
open Switch (Exact direct)
variable {raised : E .t_out} {name : E .t_string} {ref : E .t_ref}
  {head : Local.Item} {rest : Local.Items} {a : T}
  {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}

open Local
variable {k location : T}

theorem Accessor.root_table (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    Property.Table (Accessor.heap valid live) := by
  have root : getObj (Accessor.heap valid live).val Property.root.val = getObj initial (loc 21) :=
    Accessor.builtin valid live (by decide)
  have state := (Accessor.final valid live).state
  have chain := Receiver.root state
  have context : Typed.Invariant.Context (Accessor.heap valid live).val Property.caller.val := by
    rw [Property.caller,Global.entry,Typed.Invariant.projection (b:=Branch.bit false) (v:=false) rfl]
    exact .mk false chain chain ⟨[],rfl⟩ (.object (by
      rw [Accessor.builtin valid live (by decide : 21 < capacity)]
      exact initial_state.builtin (by decide)))
  refine ⟨state,context,fun k => congrArg (fun t => slot t k) root,
    Accessor.builtin valid live (by decide),?_⟩
  have missing := Property.Table.start.absent
  rw [state_projection] at missing
  unfold Property.readOwn at *
  rw [root]
  exact missing

theorem Named.receiver_resolution {w en co : Bool} (binding : Named st word v w en co)
    (self : IsObj (getObj st.val (loc i))) (strict : Bool) :
    Resolution cfg st (Receiver.context i strict) (units word) strict globalEnv := by
  refine ⟨Receiver.live binding.table.state self strict,?_,?_⟩
  · rw [Receiver.binding]
    rfl
  · rw [Receiver.binding]
    exact .hit binding.binding.place (binding.binding.ask (binding.present.has binding.table.readable))

def ForInit.nanName : Text := [78,97,78]

theorem ForInit.nan_valid : Text.Representable ForInit.nanName := by
  refine ⟨?_,by decide⟩
  intro a h
  simp [ForInit.nanName] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem ForInit.installed (valid : Text.Valid word) :
    Named (Accessor.poisoned valid) ForInit.nanName (.primitive (.number .nan)) false false false := by
  refine ⟨Accessor.root_table valid Accessor.restricted_live,ForInit.nan_valid,
    .primitive (.number _),?_⟩
  have root : getObj (Accessor.poisoned valid).val Property.root.val = getObj initial (loc 21) :=
    Accessor.builtin valid Accessor.restricted_live (by decide)
  unfold Property.readOwn
  rw [root]
  rfl

theorem ForInit.resolved (valid : Text.Valid word) (strict : Bool) :
    Resolution cfg (Accessor.poisoned valid) (Receiver.context 65538 strict)
      (units ForInit.nanName) strict globalEnv :=
  (ForInit.installed valid).receiver_resolution (Receiver.child valid Accessor.restricted_live) strict

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.root_table
#print axioms JsProof.JSCert.Source.Named.receiver_resolution
#print axioms JsProof.JSCert.Source.ForInit.nan_valid
#print axioms JsProof.JSCert.Source.ForInit.installed
#print axioms JsProof.JSCert.Source.ForInit.resolved
