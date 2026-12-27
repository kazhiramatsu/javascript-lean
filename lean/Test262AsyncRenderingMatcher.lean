import Test262AsyncNativeModel

/-!
Diagnostics only. A small grammar fragment witnesses implementation latitude in ECMA-262 (2025) §20.2.3.5. The matcher is an independent cursor over the generated text. Its domain is limited to those witnesses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRendering
open Values (Text)

def units (s : String) : Text := (bytes s).map Char.toNat

/-- Each constructor is a derivation in the NativeFunction grammar.
The computed names use member expressions on Symbol. A quoted name
uses LiteralPropertyName, not an escaped identifier. -/
inductive Name where
  | absent | apply | quoted | symbolMatch | symbolSpecies (getter : Bool)
  deriving DecidableEq, Lean.ToExpr

def Name.print : Name → Text
  | .absent => []
  | .apply => units "apply"
  | .quoted => units "\"x\""
  | .symbolMatch => units "[Symbol.match]"
  | .symbolSpecies false => units "[Symbol.species]"
  | .symbolSpecies true => units "get [Symbol.species]"

/-- The nullary production and one BindingElement with an initializer
that is a NoSubstitutionTemplate. Both have ExpectedArgumentCount zero. -/
inductive Parameters where
  | empty | template
  deriving Lean.ToExpr

def Parameters.print : Parameters → Text
  | .empty => []
  | .template => units "a=\u0060)\u0060"

structure Form where
  name : Name
  params : Parameters
  deriving Lean.ToExpr

def Form.print (f : Form) : Text :=
  units "function " ++ f.name.print ++ [40] ++ f.params.print ++ units ") { [native code] }"

/-- An underapproximation. Only the displayed grammar derivations are
generated. No converse claim is made about arbitrary native strings. -/
def Permitted (initial : Option Text) (text : Text) : Prop :=
  ∃ f : Form, text = f.print ∧ (initial = none ∨ initial = some f.name.print)

/-- Prefix of the Test262 matcher for these forms. Only ASCII spaces
occur as trivia here. Only ASCII letters occur in identifiers. -/
def spaces (s : Text) : Text := s.dropWhile (fun c => c == 32)

def letter (c : Nat) : Bool :=
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

def eatWord (s : Text) : Text × Text :=
  let rest := spaces s
  (rest.takeWhile letter,rest.dropWhile letter)

def skipAccessor (s : Text) : Text :=
  let (word,rest) := eatWord s
  if word == units "get" || word == units "set" then rest else spaces s

/-- This is stumbleUntil for the witness subset. No quoted strings or
comments occur between matching delimiters. Backtick has no special
role in this loop, unlike the actual ECMAScript lexer. -/
def stumble (opener closer : Nat) : Nat → Text → Option Text
  | _, [] => none
  | depth, c :: cs =>
    if c = opener then stumble opener closer (depth+1) cs
    else if c = closer then
      match depth with
      | 0 => some cs
      | n+1 => stumble opener closer n cs
    else stumble opener closer depth cs

def property (s : Text) : Option Text :=
  let (word,rest) := eatWord s
  if !word.isEmpty then some rest else
    match rest with
    | 91 :: cs => stumble 91 93 0 cs
    | _ => some rest

/-- Valid only on Form.print outputs. An unrecognized PropertyName
leaves the quoted string in place when expect('(') tests the cursor.
The body literals have exactly the displayed whitespace in all forms. -/
def recognize (s : Text) : Option Unit := do
  let (word,rest) := eatWord s
  guard (word == units "function")
  let rest ← property (skipAccessor rest)
  let 40 :: args := spaces rest | none
  let endArgs ← stumble 40 41 0 args
  guard (spaces endArgs == units "{ [native code] }")

def accepts (s : Text) : Bool := (recognize s).isSome

theorem quoted_rejected :
    Permitted none (units "function \"x\"() { [native code] }") ∧
      accepts (units "function \"x\"() { [native code] }") = false :=
  ⟨⟨⟨.quoted,.empty⟩,rfl,.inl rfl⟩,rfl⟩

theorem template_rejected (n : Name) :
    accepts (Form.mk n .template).print = false := by
  cases n with
  | symbolSpecies b => cases b <;> rfl
  | _ => rfl

inductive Constraint where
  | anonymous | apply | symbolMatch | symbolSpecies (getter : Bool)
  deriving Lean.ToExpr

def Constraint.preferred : Constraint → Name
  | .anonymous => .absent
  | .apply => .apply
  | .symbolMatch => .symbolMatch
  | .symbolSpecies g => .symbolSpecies g

def Constraint.initial : Constraint → Option Text
  | .anonymous => none
  | c => some c.preferred.print

theorem empty_accepted (c : Constraint) :
    accepts (Form.mk c.preferred .empty).print = true := by
  cases c with
  | symbolSpecies b => cases b <;> rfl
  | _ => rfl

theorem permitted (c : Constraint) (ps : Parameters) :
    Permitted c.initial (Form.mk c.preferred ps).print := by
  refine ⟨⟨c.preferred,ps⟩,rfl,?_⟩
  cases c with
  | anonymous => exact .inl rfl
  | _ => exact .inr rfl

theorem two_results (c : Constraint) :
    (∃ s, Permitted c.initial s ∧ accepts s = true) ∧
    (∃ s, Permitted c.initial s ∧ accepts s = false) :=
  ⟨⟨_,permitted c .empty,empty_accepted c⟩,
   ⟨_,permitted c .template,template_rejected c.preferred⟩⟩

theorem no_unconditional_pass (c : Constraint) :
    ¬ (∀ s, Permitted c.initial s → accepts s = true) := by
  intro h
  obtain ⟨s,valid,bad⟩ := (two_results c).2
  have good := h s valid
  rw [bad] at good
  cases good

end JsProof.Test262.AsyncRendering
