import Test262WhiteLexContexts
import TestNegativeLexical
import ObjectGlobalBinding

/-!
The declaration and assignment of x are distinct transitions. A direct
evaluation of a string expression returns its UTF-16 value. An empty
token list does not execute an assignment. §19.2.1.1 rejects the explicit
invalid identifier before any eval declaration is installed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhiteScript
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token lex string take different fromText)
open Negative

def key := Key.string [120]
def number (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def Variable (strict : Bool) (initial : TopLevel.Env) (n : Nat) :=
  ∃ d f, initial.declare (.script strict) key .variable = some d ∧
    d.read (.script strict) key = some .undef ∧
    d.assign (.script strict) key (number n) = some f ∧
    f.read (.script strict) key = some (number n) ∧
    f.target.own key = some (TopLevel.varProperty (number n)) ∧
    ∀ q, q ≠ key → f.target.own q = initial.target.own q

theorem declared (strict : Bool) (o : Object)
    (missing : o.own key = none) (ext : o.extensible = true) (n : Nat) :
    Variable strict ⟨o,[]⟩ n := by
  let d := o.put key (TopLevel.varProperty .undef)
  let f := d.put key (TopLevel.varProperty (number n))
  have fresh : d.own key = some (TopLevel.varProperty .undef) := Object.own_put ..
  have last : f.own key = some (TopLevel.varProperty (number n)) := Object.own_put ..
  refine ⟨⟨d,[]⟩,⟨f,[]⟩,?_,?_,?_,?_,last,?_⟩
  · rw [TopLevel.Env.declare]
    dsimp only
    rw [missing,ext]
    rfl
  · simp only [TopLevel.Env.read,TopLevel.find,fresh]
    rfl
  · simp only [TopLevel.Env.assign,TopLevel.find,fresh]
    rfl
  · simp only [TopLevel.Env.read,TopLevel.find,last]
    rfl
  · intro q ne
    exact Eq.trans (Object.own_put_other _ ne _) (Object.own_put_other _ ne _)

abbrev FreshRun (n : Nat) :=
  ∀ (strict : Bool) (o : Object), o.own key = none → o.extensible = true →
    Variable strict ⟨o,[]⟩ n

theorem setX (n : Nat) : FreshRun n := fun mode o no yes => declared mode o no yes n

def EmptyBody (text : Text) := WhiteLex.Scanned false (text.flatMap LiteralSpace.utf8) []

/-- This is a positive rejection certificate from the existing lexical
grammar. A missing scan result is never taken as an exception. -/
def invalidName (s : Text) :=
  s.all WhiteLex.bmp &&
    match LexicalErrors.recognize (s.flatMap LiteralSpace.utf8) with
    | some (.identifier .rest 0x180e) => true
    | _ => false

def Invalid (s : Text) :=
  s.all WhiteLex.bmp = true ∧ NumericText.space 0x180e = false ∧
    ∃ claim, LexicalErrors.recognize (s.flatMap LiteralSpace.utf8) = some claim ∧
      ∀ strict, ¬ LexicalErrors.Permitted strict claim

theorem lexical_error (ok : invalidName s = true) : Invalid s := by
  unfold invalidName at ok
  obtain ⟨yes,shape⟩ := (Bool.and_eq_true _ _).mp ok
  split at shape
  next matchClaim =>
    refine ⟨yes,rfl,_,matchClaim,?_⟩
    intro strict permitted
    have h := permitted.checked
    have no : LexicalErrors.permitted strict (.identifier .rest 0x180e) = false := rfl
    rw [no] at h;cases h
  next => cases shape

structure Pair where
  left : Text
  expected : Text
  deriving Repr, Lean.ToExpr

def Pair.agrees (dynamic : Bool) (p : Pair) : Bool :=
  if dynamic then
    match fromText p.left with
    | some [⟨.str text,_,_⟩] => decide (text = p.expected)
    | _ => false
  else decide (p.left = p.expected)

def Pair.Checked (dynamic : Bool) (p : Pair) : Prop :=
  if dynamic then ∃ line direct, WhiteLex.Scanned false (p.left.flatMap LiteralSpace.utf8)
    [⟨.str p.expected,line,direct⟩]
  else p.left = p.expected

theorem Pair.checked {p : Pair} (ok : p.agrees dynamic = true) : Pair.Checked dynamic p := by
  cases dynamic with
  | false => change p.left = p.expected; exact of_decide_eq_true ok
  | true =>
    unfold Pair.agrees at ok
    rw [ite_eq_left rfl] at ok
    split at ok
    next text line direct read =>
      have eq : text = p.expected := of_decide_eq_true ok
      rw [eq] at read
      exact ⟨line,direct,(WhiteLex.nested read).2⟩
    next => cases ok

theorem checked_all {pairs : List Pair} (ok : pairs.all (Pair.agrees dynamic) = true) :
    ∀ pair ∈ pairs, Pair.Checked dynamic pair := by
  intro pair hit
  induction pairs with
  | nil => cases hit
  | cons p ps ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
    cases hit with
    | head => exact Pair.checked head
    | tail _ rest => exact ih tail rest

end JsProof.Test262.WhiteScript
