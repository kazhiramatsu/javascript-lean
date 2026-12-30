import Test262StringReplaceMatrixMethod

/-! Each parsed throws assertion requires a real local TypeError.
IsRegExp and flag access occur in front of method dispatch. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)
open LiteralProtocol (rejected guardFake guardNative home fake borrowed attempt)

inductive Flag where
  | string (word : Text) | missing | nullValue
  deriving Repr, Lean.ToExpr

def Flag.value : Flag → Objects.Value
  | .string s => text s
  | .missing => .undef
  | .nullValue => .primitive .null

def Flag.valid : Flag → Bool
  | .string s => data s
  | _ => true

inductive Violation where
  | absentReceiver | nullReceiver
  | regexp (realm : Home) (pattern : Text)
  | mimic (flags : Flag)
  deriving Repr, Lean.ToExpr

def Violation.check : Violation → Bool
  | .absentReceiver | .nullReceiver => true
  | .regexp _ q => data q && (LiteralMatrix.compile q).isSome
  | .mimic flags => flags.valid &&
    match Strings.Protocol.run .es2025 guardFake attempt (fake flags.value) with
    | some (.typeError,_) => true
    | _ => false

def Violation.Throws : Violation → Prop
  | .absentReceiver => rejected guardFake (borrowed .undef) (fake .undef)
  | .nullReceiver => rejected guardFake (borrowed (.primitive .null)) (fake .undef)
  | .regexp realm q =>
    LiteralMatrix.compile q = some (LiteralReplace.pattern q) ∧
    RegExpFlags.Accessed LiteralProtocol.getter 4 3 (home realm) 0 Strings.Protocol.flags
      (.normal (text []),home realm) ∧ rejected guardNative attempt (home realm)
  | .mimic flags =>
    LiteralProtocol.isRegExp LiteralMatrix.getter (fun _ => false) (fake flags.value) (.object 0)
      = some (.normal true,fake flags.value) ∧
    ∃ t, Strings.Protocol.Executed .es2025 guardFake attempt (fake flags.value) (.typeError,t)

theorem thrown {v : Violation} (ok : v.check = true) : v.Throws := by
  cases v with
  | absentReceiver => exact LiteralProtocol.missing_receiver _ _
  | nullReceiver => exact LiteralProtocol.null_receiver _ _
  | regexp origin q =>
    have actual := (Bool.and_eq_true_iff.mp ok).2
    refine ⟨?_,LiteralProtocol.native_flags origin,LiteralProtocol.native_rejected origin⟩
    cases eq : LiteralMatrix.compile q with
    | none => rw [eq] at actual;cases actual
    | some p => rw [LiteralMatrix.compiled eq]
  | mimic flags =>
    refine ⟨LiteralProtocol.function_truth _,?_⟩
    have valid := (Bool.and_eq_true_iff.mp ok).2
    split at valid
    next t eq => exact ⟨t,Strings.Protocol.run_iff.mp eq⟩
    next => cases valid

end JsProof.Test262.StringReplaceMatrix
