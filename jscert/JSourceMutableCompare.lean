import JSourceMutableForms

/-! The computable classification is exact for outcomes in the two operational semantics. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

variable {post : E .t_state} {b jump : Bool}

variable {cmds : List Param.Command} {args : List Flow.Val}

def Param.returns (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (cmds : List Param.Command) (w : Flow.Val) : Prop :=
  ∃ t, Control.Runs cfg st.val cx.val (Sequence.block (Param.body cmds)) (Param.output t w)

theorem Param.returns_iff (slot : Param.Slot st cx v) (cfg : Input) (cmds : List Param.Command)
    (w : Flow.Val) :
    Param.returns cfg st cx cmds w ↔ w = Param.apply (Param.form cmds) v := by
  obtain ⟨t,_,_,_,all⟩ := Param.outputs slot cfg cmds
  rw [← Param.normal]
  exact ⟨fun ⟨_,r⟩ => ((all _ _).mp r).2,fun e => ⟨t,(all _ _).mpr ⟨rfl,e⟩⟩⟩

theorem Param.probe_available (f g : Param.Form) :
    ∃ st cx, Param.Slot st cx (GuardInput.actual (Param.probe f g)) := by
  apply Param.available initial_typed_state
    (initial_typed_context (b:=Branch.bit true) (v:=true) rfl) _ _
  · rw [Typed.Invariant.projection (v:=true) rfl]
    rfl
  · cases f <;> cases g <;> first | exact .primitive .undef | exact .primitive (.boolean true)

def Param.SameBody (cfg : Input) (p q : List Param.Command) : Prop :=
  ∀ st cx v, Param.Slot st cx v → ∀ w, Param.returns cfg st cx p w ↔ Param.returns cfg st cx q w

def Param.SameCall (p q : Flow.Module) : Prop :=
  ∀ args s out t, Flow.Runs (system p) (call p "run" args) s out t ↔
    Flow.Runs (system q) (call q "run" args) s out t

theorem Param.body_iff (cfg : Input) (p q : List Param.Command) :
    Param.SameBody cfg p q ↔ Param.form p = Param.form q := by
  constructor
  · intro all
    apply Decidable.byContradiction
    intro ne
    obtain ⟨s,c,slot⟩ := Param.probe_available (Param.form p) (Param.form q)
    have eq := all s c _ slot (Param.apply (Param.form p)
      (GuardInput.actual (Param.probe (Param.form p) (Param.form q))))
    rw [Param.returns_iff slot,Param.returns_iff slot] at eq
    exact Param.distinguish _ _ ne (eq.mp rfl)
  · intro eq s c x slot w
    rw [Param.returns_iff slot,Param.returns_iff slot,eq]

theorem Param.flow_iff (p q : List Param.Command) :
    Param.SameCall (Param.program p) (Param.program q) ↔ Param.form p = Param.form q := by
  rw [Param.same_iff]
  constructor
  · intro all args
    let s := Flow.Module.initial (Param.program p)
    have ran := (all args s _ _).mp (Param.calling p args s)
    exact Except.ok.inj (((Param.call_iff q args s _ _).mp ran).1)
  · intro eq args s out t
    refine (Param.call_iff p args s t out).trans (Iff.trans ?_ (Param.call_iff q args s t out).symm)
    rw [eq args]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.returns_iff
#print axioms JsProof.JSCert.Source.Param.probe_available
#print axioms JsProof.JSCert.Source.Param.body_iff
#print axioms JsProof.JSCert.Source.Param.flow_iff
