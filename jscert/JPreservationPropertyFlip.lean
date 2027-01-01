import JPreservationPropertyUpdate
import JPreservationForFlip

/-!
Both forms of a for-loop initializer write the same global property.
The test reads the updated value via GetValue, including after a reset.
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

theorem Current.store_bit (bridge : Projects (Execution.Derives cfg))
    (h : Current st word base) (safe : word ≠ arguments)
    (eq : key.val = units word) (bit : Bool) :
    ∃ next : St, ForLoop.SetBit cfg st caller key bit next ∧
      Frame st next root word ∧ Current next word (.primitive (.flag bit)) := by
  cases key with
  | mk key typed =>
    change key = units word at eq
    subst key
    have left := h.resolve (cfg := cfg)
    have right : Local.Evaluation cfg st caller (ForLoop.boolean bit) st (flag bit) :=
      Local.evaluated h.table.state h.table.context bridge (.literal (.boolean bit))
    obtain ⟨next,write,frame,updated⟩ := h.write (cfg := cfg) (cx := caller) (strict := false)
      (item := .primitive (.flag bit)) safe right.result
    have assign := left.target.assign right write bridge
    have declaration := left.initializer right write
    have seen := updated.read (cfg := cfg) (.primitive (.boolean bit))
    exact ⟨next,⟨h.bound.place.name,Local.single_decl declaration,assign,seen⟩,frame,updated⟩

theorem Current.flip (bridge : Projects (Execution.Derives cfg))
    (h : Current st word base) (safe : word ≠ arguments)
    (eq : key.val = units word) (bit : Bool) :
    ∃ mid post : St, ForLoop.Flip cfg st caller key bit mid post ∧
      Frame st post root word ∧ Current post word (.primitive (.flag false)) := by
  obtain ⟨mid,set,frame,updated⟩ := h.store_bit bridge safe eq bit
  cases bit with
  | false => exact ⟨mid,mid,⟨set,(fun bad => nomatch bad),fun _ => rfl⟩,frame,updated⟩
  | true =>
    obtain ⟨last,reset,after,seen⟩ := updated.store_bit bridge safe eq false
    exact ⟨mid,last,⟨set,fun _ => reset,(fun bad => nomatch bad)⟩,frame.trans after,seen⟩

end JsProof.JSCert.Typed.Invariant.Property
