import JSourceReceiverExit

/-! A Get can have multiple outcomes. Whenever each is a value, an
    abrupt completion or divergence, the statement has exactly those
    same outcomes. A target that evaluates the property name or base
    with effects may reach a different state before the lookup. -/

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


variable {raised : E .t_out} {req : E (.request .t_value)}
  {ans : E (.reply .t_value)} {ref : E .t_ref} {entry : E .t_state}

def Receiver.Admissible (output : E .t_out) : Prop :=
  Receiver.Jump output ∨ ∃ (post : E .t_state) (item : E .t_value) (v : Objects.Value),
    post.val.ok = true ∧ item.val = .val v ∧ output = F.out_ter_2 post item

theorem Receiver.normal (ok : post.val.ok = true) (item : x.val = .val v)
    (image : out.val = normalOut post.val (.val v)) : Receiver.Admissible out :=
  .inr ⟨post,x,v,ok,item,Subtype.ext (image.trans (PropertyRef.out_eq ok item).symm)⟩

def Receiver.Finish (cfg : Input) (entry st : E .t_state) (cx : E .t_execution_ctx)
    (actual out : E .t_out) : Prop :=
  ∃ reply, Execution.Derives cfg (.spec st cx (F.spec_get_value_ref_b_1_1 actual) reply) ∧
    Execution.Derives cfg (.stat entry cx (F.stat_expr_1_1 reply) out)

theorem Receiver.finish {actual : E .t_out} (ok : Receiver.Admissible actual) :
    Receiver.Finish cfg entry st cx actual out ↔ out = actual := by
  rcases ok with bad | ⟨s,item,v,clean,image,rfl⟩
  · constructor
    · rintro ⟨reply,run,last⟩
      have same := bad.selected (node_eq r763 (single_ok bad.clean)) run
      subst reply
      exact bad.exit.mp last
    · exact fun eq => ⟨_,bad.resume,bad.exit.mpr eq⟩
  · constructor
    · rintro ⟨reply,run,last⟩
      have raw := PropertyRef.out_eq clean image
      have result : reply.val = answer s.val (.val v) := by
        apply PropertyRef.resume clean run
        change op {} "spec_get_value_ref_b_1" [(F.out_ter_2 s item).val] = _
        rw [raw]
        exact node_eq r763 (single_ok (PropertyRef.normal_clean clean _))
      have terminal : out.val = normalOut s.val (.val v) := by
        apply PropertyRef.complete clean last
        change op {} "stat_expr_1" [reply.val] = _
        rw [result]
        exact node_eq r919 (single_ok (by simp [answer,T.ok,clean]))
      exact Subtype.ext (terminal.trans raw.symm)
    · rintro rfl
      exact ⟨F.ret_2 s item,.red_spec_ref_get_value_ref_b_1 _ _ _ _,.red_stat_expr_1 _ _ _ _⟩

theorem Receiver.lift
    (target : Local.Target cfg entry cx e.val st (PropertyRef.raw i word strict))
    (state : StateOK st.val) (addr : l.val = loc i) (name : key.val = units word)
    (valid : ∀ o, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) o) →
      Receiver.Admissible o) :
    Execution.Derives cfg (.stat entry cx (F.stat_expr_1 e) out) ↔
      Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) := by
  rw [Receiver.with_tail target state addr name]
  constructor
  · rintro ⟨reply,⟨actual,get,read⟩,last⟩
    have h := (Receiver.finish (cfg := cfg) (entry := entry) (st := st)
      (cx := cx) (out := out) (valid actual get)).mp ⟨reply,read,last⟩
    exact h.symm ▸ get
  · intro get
    obtain ⟨reply,read,last⟩ := (Receiver.finish (cfg := cfg) (entry := entry) (st := st)
      (cx := cx) (out := out) (valid out get)).mpr rfl
    exact ⟨reply,⟨out,get,read⟩,last⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.normal
#print axioms JsProof.JSCert.Source.Receiver.finish
#print axioms JsProof.JSCert.Source.Receiver.lift
