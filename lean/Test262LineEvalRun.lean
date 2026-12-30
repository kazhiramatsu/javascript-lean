import Test262LineEvalOps

/-!
Input assignments and the two resets occur in order. A false assertion branch is reachable only when that comparison disagrees. Unsupported arithmetic or syntax cannot certify the branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LineEval
open JsProof.Values (Text Number)
open JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number)
open TopLevel (Env varProperty)
open JsProof.Objects.Assign (bind_some_iff)

structure Clause (A : Type) where
  y : Nat
  z : Nat
  command : A
  expected : Objects.Value
  deriving Repr, Lean.ToExpr

abbrev Outer := Clause Op
abbrev Inner := Clause Text

inductive Program where
  | line (source : Text) (expected : Nat)
  | script (a b : Outer) (c d : Inner)
  deriving Repr, Lean.ToExpr

def inputs (strict : Bool) (s : Env) (p : Clause A) : Option Env := do
  let s ← s.assign (.script strict) (key "y") (number p.y)
  s.assign (.script strict) (key "z") (number p.z)

theorem prepare (strict : Bool) (x y z r : Objects.Value) (p : Clause A) :
    inputs strict (global x y z r) p = some (global x (number p.y) (number p.z) r) :=
  rfl

def agrees (p : Clause A) (op : Op) : Bool :=
  match op.apply (.ofNat p.y) (.ofNat p.z) with
  | none => false
  | some v => EvalResult.strictEqual v p.expected

def inner (p : Inner) : Bool :=
  match decode p.command with
  | some (.publish op) => agrees p op
  | _ => false

def literal (s : Text) (n : Nat) : Bool :=
  match decode s with
  | some (.numeral m) => decide (m = n)
  | _ => false

def approved : Program → Bool
  | .line s n => literal s n
  | .script a b c d => agrees a a.command && agrees b b.command && inner c && inner d

def Matches (p : Clause A) (op : Op) (v : Objects.Value) :=
  op.apply (.ofNat p.y) (.ofNat p.z) = some v ∧
  EvalResult.strictEqual v p.expected = true

theorem matched (ok : agrees p op = true) : ∃ v, Matches p op v := by
  unfold agrees at ok
  cases hit : op.apply (.ofNat p.y) (.ofNat p.z) with
  | none => rw [hit] at ok;cases ok
  | some v =>
    rw [hit] at ok
    exact ⟨v,hit,ok⟩

def reset (p : Clause A) (x r : Objects.Value) : Env :=
  global x (number p.y) (number p.z) r

/-- On a matched comparison the test of the no-else if is false.
The untaken diagnostic branch cannot turn a failed check into a pass. -/
def withoutElse (v expected : Objects.Value) : Option EvalResult.Completion :=
  if !(EvalResult.strictEqual v expected) then none else some (.normal .undef)

theorem Matches.completion {p : Clause A} (h : Matches p op v) :
    withoutElse v p.expected = some (.normal .undef) := by
  rw [withoutElse,h.2];rfl

def Direct (strict : Bool) (s : Env) (p : Outer) :=
  let mode := TopLevel.Goal.script strict
  ∃ x, inputs strict s p = some (reset p x .undef) ∧
    (reset p x .undef).read mode (key "y") = some (number p.y) ∧
    (reset p x .undef).read mode (key "z") = some (number p.z) ∧
    ∃ v, Matches p p.command v ∧
      (reset p x .undef).assign mode (key "x") v = some (reset p v .undef) ∧
      (reset p v .undef).read mode (key "x") = some v ∧
      (reset p v .undef).assign mode (key "x") (number 0) = some (reset p (number 0) .undef)

theorem direct (strict : Bool) (x y z : Objects.Value) (ok : agrees p p.command = true) :
    Direct strict (global x y z .undef) p := by
  obtain ⟨v,h⟩ := matched ok
  exact ⟨x,prepare ..,rfl,rfl,v,h,rfl,rfl,rfl⟩

def Published (strict : Bool) (s : Env) (p : Inner) (x v : Objects.Value) :=
  ∃ op ts initial,
    inputs strict s p = some (reset p x initial) ∧
    p.command.all WhiteLex.bmp = true ∧
    Scanned false (p.command.flatMap LiteralSpace.utf8) ts ∧ body ts = some (.publish op) ∧
    Matches p op v ∧
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text p.command))
      (reset p x initial) (.normal v) (reset p (retained strict x v) v) ∧
    (reset p (retained strict x v) v).read (.script strict) (key "result") = some v

theorem published (strict : Bool) (x y z r : Objects.Value) (ok : inner p = true) :
    ∃ v, Published strict (global x y z r) p x v := by
  unfold inner at ok
  cases parsed : decode p.command with
  | none => rw [parsed] at ok;cases ok
  | some b =>
    rw [parsed] at ok
    cases b with
    | numeral => cases ok
    | publish op =>
      obtain ⟨v,h⟩ := matched (p := p) (op := op) ok
      obtain ⟨ts,valid,scan,syntaxOK⟩ := decoded parsed
      exact ⟨v,op,ts,r,prepare ..,valid,scan,syntaxOK,h,
        performed strict parsed (publish h.1 strict x r),rfl⟩

/-- The third and fourth clauses occur after the direct outer writes.
A strict eval restores x and a sloppy eval publishes both x and result. -/
def Final (strict : Bool) (c d : Inner) (s : Env) :=
  ∃ v w,
    Published strict s c (number 0) v ∧
    (reset c (retained strict (number 0) v) v).assign (.script strict) (key "result") (number 0) =
      some (reset c (retained strict (number 0) v) (number 0)) ∧
    Published strict (reset c (retained strict (number 0) v) (number 0)) d
      (retained strict (number 0) v) w ∧
    retained strict (retained strict (number 0) v) w = (if strict then number 0 else w)

theorem Final.postcondition (ok : Final strict c d s) :
    ∃ v, EvalResult.strictEqual v d.expected = true ∧
      withoutElse v d.expected = some (.normal .undef) ∧
      (reset d (if strict then number 0 else v) v).read (.script strict) (key "result") = some v ∧
      (reset d (if strict then number 0 else v) v).read (.script strict) (key "x") =
        some (if strict then number 0 else v) := by
  obtain ⟨_,v,_,_,⟨_,_,_,_,_,_,_,h,_,read⟩,eq⟩ := ok
  rw [eq] at read
  exact ⟨v,h.2,h.completion,read,rfl⟩

def Observed (strict : Bool) (p : Program) : Prop :=
  approved p = true ∧
  match p with
  | .line s n =>
      EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text s))
        empty (.normal (number n)) empty ∧
      ∃ ts, s.all WhiteLex.bmp = true ∧ Scanned false (s.flatMap LiteralSpace.utf8) ts ∧
        body ts = some (.numeral n)
  | .script a b c d =>
      let start := global .undef .undef .undef .undef
      declarations strict = some start ∧
      Direct strict start a ∧ Direct strict (reset a (number 0) .undef) b ∧
      Final strict c d (reset b (number 0) .undef)

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | line s n =>
    change literal s n = true at ok
    unfold literal at ok
    cases parse : decode s with
    | none => rw [parse] at ok;cases ok
    | some b =>
      rw [parse] at ok
      cases b with
      | publish => cases ok
      | numeral m =>
        have eq : m = n := of_decide_eq_true ok
        subst m
        exact ⟨performed strict parse rfl,decoded parse⟩
  | script a b c d =>
    obtain ⟨abc,hd⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ab,hc⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ab
    obtain ⟨v,vOk⟩ := published strict (number 0) (number b.y) (number b.z) .undef hc
    obtain ⟨w,wOk⟩ := published strict (retained strict (number 0) v) (number c.y) (number c.z) (number 0) hd
    exact ⟨initialized strict,direct strict .undef .undef .undef ha,
      direct strict (number 0) (number a.y) (number a.z) hb,
      v,w,vOk,rfl,wOk,by cases strict <;> rfl⟩

end JsProof.Test262.LineEval
