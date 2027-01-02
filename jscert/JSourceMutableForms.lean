import JSourceMutableResult

/-! Four transformations suffice to describe the whole command grammar. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

inductive Param.Form where
  | keep
  | clear
  | constant (bit : Bool)
  deriving DecidableEq

def Param.apply : Param.Form → Flow.Val → Flow.Val
  | .keep, v => v
  | .clear, v => Param.after v
  | .constant bit, _ => Flow.flag bit

def Param.compose : Param.Command → Param.Form → Param.Form
  | .write bit, .keep => .constant bit
  | .write _, .clear => .constant false
  | .reset _, .keep => .clear
  | .reset _, .clear => .clear
  | _, .constant bit => .constant bit

def Param.form : List Param.Command → Param.Form
  | [] => .keep
  | cmd :: cmds => Param.compose cmd (Param.form cmds)

theorem Param.idempotent (v : Flow.Val) : Param.after (Param.after v) = Param.after v := by
  unfold Param.after
  cases bit : Flow.truth v <;> simp [bit]

theorem Param.compose_value (cmd : Param.Command) (f : Param.Form) (v : Flow.Val) :
    Param.apply (Param.compose cmd f) v = Param.apply f (Param.value cmd v) := by
  cases cmd with
  | write b => cases b <;> cases f <;> rfl
  | reset => cases f <;> first | rfl | exact (Param.idempotent v).symm

theorem Param.normal (cmds : List Param.Command) (v : Flow.Val) :
    Param.compute cmds v = Param.apply (Param.form cmds) v := by
  induction cmds generalizing v with
  | nil => rfl
  | cons cmd cmds ih => exact (ih _).trans (Param.compose_value cmd (Param.form cmds) v).symm

def Param.probe : Param.Form → Param.Form → List Flow.Val
  | .keep, .clear | .clear, .keep => [Flow.flag true]
  | _, _ => []

theorem Param.distinguish (f g : Param.Form) (ne : f ≠ g) :
    let v := GuardInput.actual (Param.probe f g)
    Param.apply f v ≠ Param.apply g v := by
  intro v eq
  cases f <;> cases g <;> first | exact ne rfl | contradiction | cases eq
  exact ne rfl

theorem Param.same_iff (p q : List Param.Command) :
    Param.form p = Param.form q ↔
      ∀ args, Param.compute p (GuardInput.actual args) = Param.compute q (GuardInput.actual args) := by
  constructor
  · intro e args
    rw [Param.normal,Param.normal,e]
  · intro all
    apply Decidable.byContradiction
    intro different
    have h := all (Param.probe (Param.form p) (Param.form q))
    rw [Param.normal,Param.normal] at h
    exact Param.distinguish _ _ different h

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.idempotent
#print axioms JsProof.JSCert.Source.Param.compose_value
#print axioms JsProof.JSCert.Source.Param.normal
#print axioms JsProof.JSCert.Source.Param.distinguish
#print axioms JsProof.JSCert.Source.Param.same_iff
