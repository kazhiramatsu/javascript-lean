import Test262RuntimeEnv

/-!
ECMA-262 §§13.4.2, 19.2.1.1–3. An eval call can fail while
parsing its argument or during EvalDeclarationInstantiation. Both are
runtime failures of a syntactically valid *outer* Script. We decide
only two closed shapes. Unknown arguments produce no evidence.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Runtime.Dynamic

inductive Fragment where
  | variable (name : String)
  | postfix (lineBeforeOperator : Bool)
  deriving Repr, DecidableEq

def inspect : Tokens → Option Fragment
  | [⟨.word "var", _⟩, ⟨.word x, _⟩, ⟨.semi, _⟩]
  | [⟨.word "var", _⟩, ⟨.word x, _⟩, ⟨.eq, _⟩, ⟨.number _, _⟩, ⟨.semi, _⟩] =>
    some (.variable x)
  | [⟨.word x, _⟩, ⟨.eq, _⟩, ⟨.number _, _⟩, ⟨.semi, _⟩,
      ⟨.word y, _⟩, ⟨.increment, line⟩]
  | [⟨.word x, _⟩, ⟨.eq, _⟩, ⟨.number _, _⟩, ⟨.semi, _⟩,
      ⟨.word y, _⟩, ⟨.increment, line⟩, ⟨.semi, _⟩] =>
    if fresh x && fresh y then some (.postfix line) else none
  | _ => none

-- Strings are decoded by Text.quoted. Restrict the nested source to
-- ASCII so that its Unicode scalar values and raw byte values coincide.
def lex (text : Values.Text) : Option Tokens :=
  if text.all (· < 128) then Lex.scan true (text.length + 1) true (text.map Char.ofNat)
  else none

theorem scanned {text ts} (h : lex text = some ts) :
    text.all (· < 128) = true ∧ Lex.Scanned true true (text.map Char.ofNat) ts := by
  unfold lex at h
  by_cases yes : text.all (· < 128) = true
  · simp [yes] at h
    exact ⟨yes, Lex.scan_sound h⟩
  · simp [yes] at h

def strictReserved (x : String) : Bool :=
  ["implements", "interface", "let", "package", "private", "protected", "public",
    "static", "yield", "arguments", "eval"].contains x

-- A necessary condition for reaching evaluation of this eval body.
-- In the postfix case the alternative would be a prefix increment
-- followed by a semicolon or end of input, with no operand.
def Admissible (s : State) (strict : Bool) : Fragment → Prop
  | .variable x =>
    (strict = true → strictReserved x = false) ∧
    (strict = false → find x s.lexical = none)
  | .postfix line => line = false

def violates (s : State) (strict : Bool) : Fragment → Bool
  | .variable x => if strict then strictReserved x else (find x s.lexical).isSome
  | .postfix line => line

theorem violates_iff (s : State) (strict : Bool) (f : Fragment) :
    violates s strict f = true ↔ ¬ Admissible s strict f := by
  cases f with
  | «variable» x =>
    cases strict <;> cases e : find x s.lexical <;> simp [Admissible, violates, e]
  | «postfix» line => simp [Admissible, violates]

-- No directive occurs in the two recognized shapes. Only a direct
-- call can inherit the enclosing Script's strictness.
def rejects (s : State) (direct strict : Bool) (text : Values.Text) : Bool :=
  match lex text >>= inspect with
  | none => false
  | some f => violates s (direct && strict) f

def SyntaxError (s : State) (direct strict : Bool) (text : Values.Text) : Prop :=
  ∃ ts f, lex text = some ts ∧ inspect ts = some f ∧ ¬ Admissible s (direct && strict) f

theorem rejects_iff {s direct strict text} :
    rejects s direct strict text = true ↔ SyntaxError s direct strict text := by
  constructor
  · intro h
    cases l : lex text with
    | none => simp [rejects, l] at h
    | some ts =>
      cases i : inspect ts with
      | none => simp [rejects, l, i] at h
      | some f =>
        refine ⟨ts, f, l, i, (violates_iff _ _ _).mp ?_⟩
        simp [rejects, l, i] at h
        exact h
  · rintro ⟨ts, f, l, i, bad⟩
    simp [rejects, l, i]
    exact (violates_iff _ _ _).mpr bad

theorem indirect (s : State) (strict : Bool) (text : Values.Text) :
    rejects s false strict text = rejects s false false text := by rfl

end JsProof.Test262.Runtime.Dynamic
