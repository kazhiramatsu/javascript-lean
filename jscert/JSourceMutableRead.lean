import JSourceMutableCall

/-! Decode any length of the supported command grammar with a mandatory final return. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

def Param.decode : Flow.Stmt → Option Param.Command
  | .expr (.assign (.ident "x") (.lit (.primitive (.flag b)))) => some (.write b)
  | .forLoop (.ident "x") (.assign (.ident "x") (.lit (.primitive (.flag false))))
      (.block []) => some (.reset false)
  | .forLoop (.ident "x") (.assign (.ident "x") (.lit (.primitive (.flag false))))
      (.block [.nextLoop]) => some (.reset true)
  | _ => none

theorem Param.decode_iff (stmt : Flow.Stmt) (cmd : Param.Command) :
    Param.decode stmt = some cmd ↔ stmt = Param.flow cmd := by
  constructor
  · intro h
    unfold Param.decode at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    cases cmd with
    | write => rfl
    | reset jump => cases jump <;> rfl

def Param.atEnd : Flow.Stmt → List Flow.Stmt → Option (List Param.Command)
  | .ret (.ident "x"),[] => some []
  | _,_ => none

def Param.read : List Flow.Stmt → Option (List Param.Command)
  | [] => none
  | s :: rest =>
    match Param.decode s with
    | some cmd => (Param.read rest).map (cmd :: ·)
    | none => Param.atEnd s rest

theorem Param.decode_all (cmds : List Param.Command) :
    Param.read (Param.instructions cmds) = some cmds := by
  induction cmds with
  | nil => rfl
  | cons cmd rest ih =>
    change Param.read (Param.flow cmd :: Param.instructions rest) = _
    rw [Param.read,(Param.decode_iff _ cmd).mpr rfl,ih]
    rfl

theorem Param.read_iff (body : List Flow.Stmt) (cmds : List Param.Command) :
    Param.read body = some cmds ↔ body = Param.instructions cmds := by
  refine ⟨?_,fun h => by rw [h,Param.decode_all]⟩
  induction body generalizing cmds with
  | nil => intro h; cases h
  | cons s next ih =>
    intro h
    rw [Param.read] at h
    cases head : Param.decode s with
    | none =>
      rw [head] at h
      change Param.atEnd s next = some cmds at h
      unfold Param.atEnd at h
      split at h <;> cases h <;> rfl
    | some cmd =>
      rw [head] at h
      change (Param.read next).map (cmd :: ·) = some cmds at h
      cases tail : Param.read next with
      | none => rw [tail] at h; cases h
      | some rest =>
        rw [tail] at h
        cases h
        rw [(Param.decode_iff _ _).mp head,ih rest tail]
        rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.decode_iff
#print axioms JsProof.JSCert.Source.Param.decode_all
#print axioms JsProof.JSCert.Source.Param.read_iff
