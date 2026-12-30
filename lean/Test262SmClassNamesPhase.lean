import Test262SmClassNamesScan

/-!
Cover grammar checks for object literals, ordinary statements, accessors, adjacent numeric literals and unquoted @. A possible result carries no syntax-validity claim.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Values (Text)
open JsProof.Test262.Runtime (Tokens Token Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded repack)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
namespace Dynamic

inductive Phase where
  | start | expression | value | data | key (accessor : Bool) | atom (accessor : Bool)
  | afterName (accessor : Bool) | params | close | body | rhs | identifier
  | letter | decimal | functionName | openParen | closeParen | block | statement
  | member | array | subscript | bracket | called | argument | invocation | free

-- At each committed prefix we exclude a small subset of impossible
-- continuations. The remaining continuations keep delimiter checks.
def Phase.consume : Phase → Lexeme → Option Phase
  | .start,.lp => some .expression
  | .expression,.lc => some .value
  | .value,.lb => some (.key false)
  | .value,.word "get" | .value,.word "set" => some .data
  | .data,.lb => some (.key true)
  | .key _,.word "if" => none
  | .key a,.word _ | .key a,.number _ => some (.atom a)
  | .atom _,.comma | .atom _,.semi => none
  | .atom a,.rb => some (.afterName a)
  | .afterName false,.colon => some .rhs
  | .rhs,.word "name" => some .identifier
  | .identifier,.colon => none
  | .afterName _,.lp => some .params
  | .afterName _,_ => none
  | .params,.colon => none
  | .params,.rp => some .body
  | .params,.word "a" => some .close
  | .close,.rp => some .body
  | .body,.lc => some .free
  | .body,_ => none
  | .start,.word "a" => some .letter
  | .letter,.dot => some .decimal
  | .decimal,.number _ => none
  | .start,.word "function" => some .functionName
  | .functionName,.word "f" => some .openParen
  | .openParen,.lp => some .closeParen
  | .closeParen,.rp => some .block
  | .block,.lc => some .statement
  | .statement,.lc => some .statement
  -- After an inner array closes, ':' cannot start the next token
  -- of an outer ArrayLiteral element. The ObjectLiteral property
  -- production with a computed name requires braces at the outside.
  | .statement,.lb | .array,.lb => some .subscript
  | .start,.lb => some .array
  | .array,.word "set" | .array,.word "get"
  | .statement,.word "set" | .statement,.word "get" => some .member
  | .member,.lb => some .subscript
  | .subscript,.word _ => some .bracket
  | .bracket,.rb => some .called
  | .called,.colon => none
  | .called,.lp => some .argument
  | .argument,.word "a" => some .invocation
  | .argument,.rp | .invocation,.rp => some .identifier
  | _,_ => some .free

def advance (p : Phase) (t : Token) : Option Phase :=
  if t.lexeme = SmMethodGrammar.invalidToken then none else p.consume t.lexeme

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


end Dynamic

end JsProof.Test262.SmClassNames
