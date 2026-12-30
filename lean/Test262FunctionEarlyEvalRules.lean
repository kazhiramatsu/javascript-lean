import Test262FunctionEarlyEvalLex

/-! The existing negative parameter rules supply ordinary, arrow
and method signatures. Body lexical names and the restricted arrow
boundary are independent checks. Literal defaults are numeric. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionEarlyEval
open Objects
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)
open Values (Text)
open Assign (bind_some_iff)
open Negative.Bindings (Definition Parameter Signature signatureOk boundNames fresh fresh_iff)

inductive Family where
  | ordinary
  | arrow
  | method
  deriving Lean.ToExpr

def Family.production : Family → Definition
  | .ordinary => .function
  | .arrow => .arrow
  | .method => .method

inductive Item where
  | simple (name : String)
  | initialized (name : String)
  | rest (name : String)
  deriving Lean.ToExpr

def Item.param : Item → Parameter
  | .simple x => .simple x
  | .initialized x => .initialized [x]
  | .rest x => .rest [x]

inductive Body where
  | empty
  | variableName (name : String)
  | lexical (name : String) (missingConstInit : Bool)
  deriving Lean.ToExpr

def Body.allowed (names : List String) : Body → Bool
  | .lexical x missing => !missing && fresh x names
  | _ => true

def Body.Legal (names : List String) : Body → Prop
  | .lexical x missing => missing = false ∧ x ∉ names
  | _ => True

theorem Body.legal_iff (body : Body) (names : List String) :
    body.allowed names = true ↔ body.Legal names := by
  cases body with
  | lexical x missing =>
    change (!missing && fresh x names) = true ↔ missing = false ∧ x ∉ names
    rw [Bool.and_eq_true,Bool.not_eq_true',fresh_iff]
  | empty | variableName => exact ⟨fun _ => trivial,fun _ => rfl⟩

structure Head where
  family : Family
  items : List Item
  body : Body
  gap : Bool := false
  deriving Lean.ToExpr

def Head.params (h : Head) := h.items.map Item.param

def Head.valid (strict : Bool) (h : Head) :=
  !h.gap && (signatureOk strict h.family.production false h.params &&
    h.body.allowed (boundNames h.params))

structure Head.Legal (strict : Bool) (h : Head) : Prop where
  tight : h.gap = false
  signature : Signature strict h.family.production false h.params
  locals : h.body.Legal (boundNames h.params)

theorem Head.valid_iff (h : Head) :
    h.valid strict = true ↔ h.Legal strict := by
  rw [valid,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_true,
    SmStrictFormals.signature_iff,Body.legal_iff]
  exact ⟨fun yes => ⟨yes.1,yes.2.1,yes.2.2⟩,fun yes =>
    ⟨yes.tight,yes.signature,yes.locals⟩⟩

inductive Rejection (strict : Bool) (h : Head) : Prop where
  | newline : h.gap = true → Rejection strict h
  | formals : ¬ Signature strict h.family.production false h.params → Rejection strict h
  | body : ¬ h.body.Legal (boundNames h.params) → Rejection strict h

theorem rejects_iff (h : Head) : h.valid strict = false ↔ Rejection strict h := by
  constructor
  · intro no
    cases gap : h.gap with
    | true => exact .newline gap
    | false =>
      cases signature : signatureOk strict h.family.production false h.params with
      | false => exact .formals fun yes =>
        Bool.noConfusion (signature.symm.trans yes.checked)
      | true =>
        exact .body fun legal => Bool.noConfusion
          (no.symm.trans ((h.valid_iff).mpr ⟨gap,SmStrictFormals.signature_iff.mp signature,legal⟩))
  · intro bad
    cases equality : h.valid strict with
    | false => rfl
    | true =>
      have legal := h.valid_iff.mp equality
      cases bad with
      | newline line => exact Bool.noConfusion (line.symm.trans legal.tight)
      | formals rejected => exact (rejected legal.signature).elim
      | body rejected => exact (rejected legal.locals).elim

theorem excludes (bad : Rejection strict h) : ¬ h.Legal strict :=
  fun valid => Bool.noConfusion (((rejects_iff h).mpr bad).symm.trans (h.valid_iff.mpr valid))

end JsProof.Test262.FunctionEarlyEval
