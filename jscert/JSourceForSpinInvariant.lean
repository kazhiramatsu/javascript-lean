import JSourceForSpinTrace

/-! An inductive invariant that reestablishes a complete iteration supplies an infinite trace. -/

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

def Spin.Recurrent (cfg : Input) (cx : E .t_execution_ctx) (labs : Switch.Labels)
    (guard change : E (.opt .t_expr)) (p : E .t_stat)
    (inv : E .t_state → Switch.Saved → Prop) :=
  ∀ s v, inv s v →
    ∃ t w, Spin.Turn cfg cx labs guard change p s v t w ∧ inv t w

theorem Spin.Recurrent.trace (closed : Spin.Recurrent cfg cx labs guard change p inv)
    (start : inv st m) :
    ∃ states values, states 0 = st ∧ values 0 = m ∧ Spin.Trace cfg cx labs guard change p states values ∧
      (∀ k, inv (states k) (values k)) ∧ (∀ k, StateOK (states (k+1)).val) := by
  let Point := {a : E .t_state × Switch.Saved // inv a.1 a.2}
  let first : Point := ⟨(st,m),start⟩
  have canStep : ∀ a : Point, ∃ b : Point, Spin.Turn cfg cx labs guard change p
      a.val.1 a.val.2 b.val.1 b.val.2 := by
    intro a
    obtain ⟨t,w,step,ok⟩ := closed _ _ a.property
    exact ⟨⟨(t,w),ok⟩,step⟩
  let next := fun a => Classical.choose (canStep a)
  let stream := fun k => Nat.rec (motive := fun _ => Point) first (fun _ a => next a) k
  let states := fun k => (stream k).val.1
  let values := fun k => (stream k).val.2
  have steps : Spin.Trace cfg cx labs guard change p states values :=
    fun k => Classical.choose_spec (canStep (stream k))
  exact ⟨states,values,rfl,rfl,steps,fun k => (stream k).property,fun k => (steps k).final⟩

theorem Spin.Recurrent.infinite (closed : Spin.Recurrent cfg cx labs guard change p inv)
    (start : inv st m) : Spin.Infinite cfg cx labs guard change p st m := by
  obtain ⟨ss,v,a,b,steps,_⟩ := closed.trace start
  exact ⟨ss,v,a,b,steps⟩

theorem Spin.characterization :
    Spin.Infinite cfg cx labs guard change p st m ↔
      ∃ domain, domain st m ∧ Spin.Recurrent cfg cx labs guard change p domain :=
  ⟨fun h => ⟨Spin.Infinite cfg cx labs guard change p,h,fun _ _ point => point.forces⟩,
   fun ⟨_,start,closed⟩ => closed.infinite start⟩

theorem Spin.Infinite.prepend (h : Spin.Infinite cfg cx labs guard change p post slot)
    (first : Spin.Turn cfg cx labs guard change p st m post slot) :
    Spin.Infinite cfg cx labs guard change p st m := by
  let inv := fun t v => (t = st ∧ v = m) ∨ Spin.Infinite cfg cx labs guard change p t v
  have closed : Spin.Recurrent cfg cx labs guard change p inv := by
    rintro _ _ (⟨rfl,rfl⟩|rest)
    · exact ⟨_,_,first,.inr h⟩
    · obtain ⟨_,_,step,tail⟩ := rest.forces
      exact ⟨_,_,step,.inr tail⟩
  exact closed.infinite (.inl ⟨rfl,rfl⟩)

theorem Spin.Infinite.after_prefix (h : Spin.Infinite cfg cx labs guard change p post slot)
    (path : Spin.Prefix cfg cx labs guard change p count st m post slot) :
    Spin.Infinite cfg cx labs guard change p st m := by
  induction path with
  | nil => exact h
  | cons first _ ih => exact (ih h).prepend first

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.Recurrent.trace
#print axioms JsProof.JSCert.Source.Spin.Recurrent.infinite
#print axioms JsProof.JSCert.Source.Spin.characterization
#print axioms JsProof.JSCert.Source.Spin.Infinite.prepend
#print axioms JsProof.JSCert.Source.Spin.Infinite.after_prefix
