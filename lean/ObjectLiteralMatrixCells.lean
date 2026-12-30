import ObjectLiteralMatrixPairs

/-! A literal constructor is read as a sequence of PatternCharacter
atoms. It must not carry syntax characters. The empty noncapturing
literal is a separate grammar production. Only the g flag is present. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralMatrix
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCallback (Body Fits)
open LiteralCursor (heap)
open Enumerate (Fields Rows Visible namesOf item create created)

inductive Source where
  | construct (word : Text)
  | epsilon
  deriving DecidableEq, Repr, Lean.ToExpr

def Source.word : Source → Text
  | .construct q => q
  | .epsilon => []

def unitAllowed (c : Nat) :=
  decide (c < 65536) &&
  ![10,13,8232,8233,36,40,41,42,43,46,47,63,91,92,93,94,123,124,125].contains c

def compile : Text → Option RegExpCore.Pattern
  | [] => some .empty
  | c::cs => do
    if unitAllowed c then
      let more ← compile cs
      return .seq (.one (LiteralReplace.unit c)) more
    else none

def Source.compileG (src : Source) : Option RegExpCore.Code := do
  let p ← match src with
    | .epsilon => some RegExpCore.Pattern.empty
    | .construct q => compile q
  return ⟨p,0,true,false,false⟩

structure Query where
  subject : Text
  source : Source
  deriving DecidableEq, Repr, Lean.ToExpr

def Query.search (c : Query) := c.source.word

def Query.valid (miss : Bool) (c : Query) :=
  (data c.subject && data c.search && c.source.compileG.isSome) &&
    (if miss then (Replacement.positions .all c.subject c.search).isEmpty else true)

structure Checked (miss : Bool) (c : Query) : Prop where
  input : Fits 64 c.subject
  search : Fits 64 c.search
  compiled : c.source.compileG = some (LiteralReplace.code c.search)
  absent : miss = true → ∀ i, ¬At c.subject c.search i

theorem compiled {q : Text} {p : RegExpCore.Pattern} (ok : compile q = some p) :
    p = LiteralReplace.pattern q := by
  induction q generalizing p with
  | nil => cases ok;rfl
  | cons c rest ih =>
    rw [compile] at ok
    split at ok
    next yes =>
      obtain ⟨more,tail,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      rw [ih tail]
      rfl
    next => cases ok

theorem compile_g {p : Source} (ok : p.compileG.isSome = true) :
    p.compileG = some (LiteralReplace.code p.word) := by
  cases p with
  | epsilon => rfl
  | construct q =>
    unfold Source.compileG at ok ⊢
    dsimp only at ok ⊢
    cases eq : compile q with
    | none => rw [eq] at ok;cases ok
    | some pat => rw [compiled eq];rfl

theorem checked {miss : Bool} {c : Query} (ok : c.valid miss = true) : Checked miss c := by
  obtain ⟨args,success⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds,compileSource⟩ := Bool.and_eq_true_iff.mp args
  obtain ⟨str,pat⟩ := Bool.and_eq_true_iff.mp bounds
  refine ⟨fits str,fits pat,compile_g compileSource,?_⟩
  rintro rfl i
  rw [ite_eq_left rfl] at success
  cases sites : Replacement.positions .all c.subject c.search with
  | cons _ _ => rw [sites] at success;cases success
  | nil =>
    cases Replacement.positions_iff.mp sites with
    | done no => exact no i (Nat.zero_le _)

end JsProof.Objects.LiteralMatrix
