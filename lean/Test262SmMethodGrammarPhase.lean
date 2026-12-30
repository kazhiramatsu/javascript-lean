import Test262SmMethodGrammarScan

/-!
Necessary conditions on one-line dynamic Function bodies. The outer brace of a leading block starts a statement, while an object member follows the assignment operator. The property-name restriction is committed only for selected names, preserving the contextual async generator grammar. A failed step supplies a concrete conflicting token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodGrammar
open Values (Text)
open JsProof.Test262.Runtime (Tokens Token Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded repack)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)

inductive Phase where
  | start | statement | call | empty | adjacent | operator | rhs
  | property | afterName | accessor | generator | params | close
  | body | expression | number | free

-- Only committed prefixes restrict the next token. The free state
-- discards the syntactic obligation while retaining delimiter checks.
def Phase.consume : Phase → Lexeme → Option Phase
  | .start, .lc => some .statement
  | .start, .word "b" => some .operator
  | .statement, .star => none
  | .statement, .word "a" => some .call
  | .call, .lp => some .empty
  | .empty, .rp => some .adjacent
  | .adjacent, .lc => none
  | .operator, .eq => some .rhs
  | .rhs, .lc => some .property
  | .property, .lp | .property, .comma => none
  | .property, .star => some .generator
  | .property, .word "get" | .property, .word "set" => some .accessor
  | .property, .word "a" => some .afterName
  | .accessor, .word _ | .generator, .word _ => some .params
  | .generator, .lp | .generator, .lc => none
  | .params, .lp => some .close
  | .params, _ => none
  | .accessor, .star | .afterName, .star | .afterName, .lc => none
  | .afterName, .lp | .accessor, .lp => some .close
  | .afterName, .colon => some .expression
  | .expression, .number _ => some .number
  | .expression, .comma | .expression, .star => none
  | .number, .comma => some .property
  | .close, .rp => some .body
  | .body, .lc => some .free
  | .body, _ => none
  | _, _ => some .free

def advance (p : Phase) (t : Token) : Option Phase :=
  if t.lexeme = invalidToken then none else p.consume t.lexeme

def walk : Phase → Tokens → Bool
  | _,[] => true
  | p,t::ts => match advance p t with
    | some q => walk q ts
    | none => false

inductive Consistent : Phase → Tokens → Prop
  | done : Consistent p []
  | step : advance p t = some q → Consistent q ts → Consistent p (t::ts)

inductive Offending : Phase → Tokens → Prop
  | here : advance p t = none → Offending p (t::ts)
  | more : advance p t = some q → Offending q ts → Offending p (t::ts)

theorem walk_iff {p ts} : walk p ts = true ↔ Consistent p ts := by
  constructor
  · induction ts generalizing p with
    | nil => intro _; exact .done
    | cons t ts ih =>
      rw [walk]
      cases step : advance p t with
      | none => intro ok; cases ok
      | some _ => exact fun ok => .step step (ih ok)
  · intro ok
    induction ok with
    | done => rfl
    | step hit _ ih => rw [walk,hit];exact ih

theorem fault_iff {p ts} : walk p ts = false ↔ Offending p ts := by
  constructor
  · induction ts generalizing p with
    | nil => intro ok; cases ok
    | cons t ts ih =>
      rw [walk]
      cases step : advance p t with
      | none => exact fun _ => .here step
      | some _ => exact fun ok => .more step (ih ok)
  · intro ok
    induction ok with
    | here hit => rw [walk,hit]
    | more hit _ ih => rw [walk,hit];exact ih

def candidate (t : Tokens) :=
  match nest [] t with
  | some [] => walk .start t
  | _ => false

def Possible (t : Tokens) := Matched [] t [] ∧ Consistent .start t

theorem candidate_iff {t} : candidate t = true ↔ Possible t := by
  constructor
  · unfold candidate
    cases eq : nest [] t with
    | none => intro ok; cases ok
    | some needs =>
      cases needs with
      | nil => exact fun ok => ⟨nest_iff.mp eq,walk_iff.mp ok⟩
      | cons => intro ok;cases ok
  · rintro ⟨matched,ok⟩
    unfold candidate
    rw [nest_iff.mpr matched]
    exact walk_iff.mpr ok

theorem exclusion {t} (bad : candidate t = false) :
    (¬ Matched [] t []) ∨ Offending .start t := by
  unfold candidate at bad
  cases eq : nest [] t with
  | none =>
    left
    intro ok
    rw [nest_iff.mpr ok] at eq
    cases eq
  | some needs =>
    cases needs with
    | nil => rw [eq] at bad; exact .inr (fault_iff.mp bad)
    | cons =>
      left
      intro ok
      rw [nest_iff.mpr ok] at eq
      cases eq

theorem no_body {t} (no : t.lexeme ≠ .lc) : advance .body t = none := by
  unfold advance
  split
  · rfl
  · have hit : Phase.consume .body t.lexeme = none := by
      cases eq : t.lexeme <;> first | rfl | exact False.elim (no eq)
    exact hit

theorem accessor_parameter {name : String} :
    Phase.consume .property (.word "get") = some .accessor ∧
    Phase.consume .accessor (.word name) = some .params ∧
    Phase.consume .params .star = none := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.SmMethodGrammar
