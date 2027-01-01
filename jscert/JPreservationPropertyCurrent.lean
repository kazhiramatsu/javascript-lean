import JPreservationPropertyMissing
import JPreservationLocalEvaluate

/-!
A global created by non-strict direct eval is enumerable, configurable
and writable. The lookup is parameterized by its observed value, so a
repeated declaration is independent of the contents of that property.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)

open Script.Global (at_spec_env_record_has_binding at_spec_env_record_has_binding_1)
open Local (Place Asked)
variable {provide bit : Bool}

open Script
open Script.Global (arguments spelling globalLoc globalEnv_clean OrdinaryHas Vacant ChainMiss)

structure Current (st : St) (word : Values.Text) (base : Objects.Value) : Prop where
  table : Table st
  name : Values.Text.Representable word
  found : readOwn st.val root.val (.string word) = some (.data base true true true)

theorem Current.layout (h : Current st word base) :
    ∃ obj c m, HeapReplay.Ready st root obj c m ∧ Ordinary obj c m ∧
      obj.own (.string word) = some (.data base true true true) := by
  obtain ⟨o,c,m,r,a,_⟩ := h.table.heap
  have found := h.found
  unfold readOwn at found
  rw [r.found] at found
  exact ⟨o,c,m,r,a,found⟩

theorem Current.bound (h : Current st word base) :
    BoundTo st globalEnv (units word) root false :=
  root_binding h.table.state ⟨word,rfl,h.name⟩

theorem Current.present (h : Current st word base) :
    Present st root (HeapReplay.key h.name.1) (.data base true true true) := by
  obtain ⟨o,c,m,r,a,found⟩ := h.layout
  exact a.present r h.name.1 h.table.state found

theorem Current.asked (h : Current st word base) :
    Asked cfg st cx globalEnv (units word) true :=
  h.bound.ask (h.present.has h.table.readable)

theorem Current.prepare (h : Current st word base) :
    Local.Prepare cfg st cx globalEnv (units word) true strict true st :=
  ⟨h.bound.place,h.asked,fun _ => rfl,(by intro bad; cases bad),h.table.state,.refl _⟩

theorem call_stack : (caller.val.atN 0).args = [globalEnv] := by
  change ((F.execution_ctx_initial_1 (Branch.bit false)).val.atN 0).args = _
  rw [projection (b := Branch.bit false) (v := false) rfl]; rfl

theorem Current.resolve (h : Current st word base) :
    Local.Resolution cfg st caller (units word) false globalEnv := by
  refine ⟨h.table.context,Local.root_mode false,?_⟩
  rw [call_stack]
  exact .hit h.bound.place h.asked

theorem Current.read (h : Current st word base) (value : Value st.val (.val base)) :
    Local.Evaluation cfg st caller (Local.identifier (units word)) st (.val base) := by
  have state := h.table.state
  have res := h.resolve (cfg := cfg)
  have src := Local.identifier_source res.place.name
  have typed := Local.identifier_typed res.place.name
  have query := h.bound.read_data (key := HeapReplay.key h.name.1) (cfg := cfg)
    (cx := caller) h.present h.table.readable value false
  exact ⟨state,res.context,src,typed,state,.refl _,value,
    res.response.fetch src typed state (.reference (res.place.valid false)) query⟩

end JsProof.JSCert.Typed.Invariant.Property
