import JSourceForSpinPrefix

/-! Infinite traces consist of completed finite iterations, each with an actual evaluation of its body. -/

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
open Switch (Exact fields5 fields6)
open ForLoop (no_init no_init_clean)
variable {labs : E (.seq .t_label)} {p : E .t_stat} {guard change : E (.opt .t_expr)}
  {m slot : E .t_resvalue} {record : E .t_res} {prior : E .t_out} {r : T} {n : Nat}
open ForLoop (some_clean some_value optional_inj receipt_clean invert false_receipt reply_ok)
open Local (Evaluation)
variable {next : E .t_state} {atomExpr observed : T}
variable {entry middle : E .t_state}
variable {count length : Nat} {saved : Switch.Saved}
  {inv : E .t_state → Switch.Saved → Prop}
variable {states : Nat → E .t_state} {values : Nat → Switch.Saved}

def Spin.Trace (cfg : Input) (cx : E .t_execution_ctx) (labs : Switch.Labels)
    (guard change : E (.opt .t_expr)) (p : E .t_stat)
    (states : Nat → E .t_state) (values : Nat → Switch.Saved) :=
  ∀ k, Spin.Turn cfg cx labs guard change p (states k) (values k) (states (k+1)) (values (k+1))

def Spin.Infinite (cfg : Input) (cx : E .t_execution_ctx) (labs : Switch.Labels)
    (guard change : E (.opt .t_expr)) (p : E .t_stat) (st : E .t_state) (m : Switch.Saved) :=
  ∃ states values, states 0 = st ∧ values 0 = m ∧ Spin.Trace cfg cx labs guard change p states values

theorem Spin.Trace.take (trace : Spin.Trace cfg cx labs guard change p states values) (count : Nat) :
    Spin.Prefix cfg cx labs guard change p count (states 0) (values 0) (states count) (values count) := by
  induction count with
  | zero => exact .nil
  | succ k ih => exact ih.append (.cons (trace k) .nil)

theorem Spin.Infinite.arbitrary (h : Spin.Infinite cfg cx labs guard change p st m) (count : Nat) :
    ∃ last v, Spin.Prefix cfg cx labs guard change p count st m last v := by
  obtain ⟨states,values,rfl,rfl,trace⟩ := h
  exact ⟨_,_,trace.take count⟩

theorem Spin.Infinite.forces (h : Spin.Infinite cfg cx labs guard change p st m) :
    ∃ t v, Spin.Turn cfg cx labs guard change p st m t v ∧
      Spin.Infinite cfg cx labs guard change p t v := by
  obtain ⟨states,values,rfl,rfl,trace⟩ := h
  exact ⟨_,_,trace 0,fun k => states (k+1),fun k => values (k+1),rfl,rfl,fun k => trace (k+1)⟩

theorem Spin.Infinite.no_head (h : Spin.Infinite cfg cx labs guard change p st m) (out : E .t_out) :
    ¬Execution.Derives cfg (.stat st cx (F.stat_for_2_5 labs m guard change p) out) := by
  intro run
  obtain ⟨k,bound⟩ := bounded_iff.mp run
  obtain ⟨_,_,path⟩ := h.arbitrary k
  have bad := path.height bound
  omega

theorem Spin.Infinite.no_statement
    (h : Spin.Infinite cfg cx labs guard change p st F.resvalue_empty_0) (out : E .t_out) :
    ¬Execution.Derives cfg (.stat st cx (F.stat_for_5 labs F.None_0 guard change p) out) := by
  intro run
  obtain ⟨_,bound⟩ := bounded_iff.mp run
  obtain ⟨_,_,⟨hl,hp,_,_,_,_,_,_,check,_,_,_,_,update⟩,_⟩ := h.forces
  exact h.no_head out (Spin.begin_empty hl check.clean update.clean hp bound.grow).erase

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.Trace.take
#print axioms JsProof.JSCert.Source.Spin.Infinite.arbitrary
#print axioms JsProof.JSCert.Source.Spin.Infinite.forces
#print axioms JsProof.JSCert.Source.Spin.Infinite.no_head
#print axioms JsProof.JSCert.Source.Spin.Infinite.no_statement
