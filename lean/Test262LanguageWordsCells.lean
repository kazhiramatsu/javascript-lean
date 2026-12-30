import Test262LanguageWordsLex
import Test262LexicalDynamicState

/-!
Global var declarations and independent lexical blocks on an initially
fresh name use the shared TopLevel environment abstraction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LanguageWords
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)
open Negative.Names (Permitted violation)
open Directive (key number)
open TopLevel (Env varProperty)

def empty : Env := ⟨{},[]⟩
def installed (k : Key) (v : Objects.Value) : Env :=
  ⟨empty.target.put k (varProperty v),[]⟩

def value : Option Nat → Objects.Value
  | none => .undef
  | some n => number n

def create (mode : Bool) (k : Key) (n : Option Nat) : Option Env := do
  let s ← empty.declare (.script mode) k .variable
  match n with
  | none => return s
  | some x => s.assign (.script mode) k (number x)

theorem own (k : Key) (v : Objects.Value) :
    (installed k v).target.own k = some (varProperty v) := Object.own_put ..

theorem read (mode : Bool) (k : Key) (v : Objects.Value) :
    (installed k v).read (.script mode) k = some v := by
  change (match TopLevel.Goal.script mode, (installed k v).target.own k with
    | .script _, some (.data w true true false) => some w
    | _, _ => none) = some v
  rw [own]
  rfl

theorem reassigned (mode : Bool) (k : Key) (v w : Objects.Value) :
    (installed k v).assign (.script mode) k w = some (installed k w) := by
  change (match TopLevel.Goal.script mode, (installed k v).target.own k with
    | .script _, some (.data _ true true false) =>
      some { installed k v with target := (installed k v).target.put k (varProperty w) }
    | _, _ => none) = some (installed k w)
  rw [own]
  change some (⟨{properties := if k = k then [(k,varProperty w)]
      else [(k,varProperty v),(k,varProperty w)]},[]⟩ : Env) = _
  rw [ite_eq_left rfl]
  rfl

theorem created (mode : Bool) (k : Key) (n : Option Nat) :
    create mode k n = some (installed k (value n)) := by
  cases n with
  | none => rfl
  | some m => exact reassigned mode k .undef (number m)

def slot (s : Env) (k : Key) (mutable : Bool) := s.push k ⟨none,mutable⟩
def ready (s : Env) (k : Key) (mutable : Bool) (v : Objects.Value) :=
  (slot s k mutable).push k ⟨some v,mutable⟩

/-- The local slot is uninitialized on entry. Its value and mutability
are visible inside this block only. Restoring the enclosing environment
recovers the same target, including the second var initializer. -/
def Block (s : Env) (mode : Bool) (k : Key) (mutable : Bool) (v : Objects.Value) :=
  let first := slot s k mutable
  let t := ready s k mutable v
  s.declare (.script mode) k (if mutable then .mutable else .constant) = some first ∧
  first.read (.script mode) k = none ∧
  first.initialize k v = some t ∧
  t.read (.script mode) k = some v ∧
  t.target = s.target ∧
  ∀ w, (t.assign (.script mode) k w).isSome = mutable

theorem block (mode : Bool) (k : Key) (old v : Objects.Value) (mutable : Bool) :
    Block (installed k old) mode k mutable v := by
  refine ⟨?_,TopLevel.read_head .., TopLevel.initialize_head .., TopLevel.read_head ..,rfl,?_⟩
  · cases mutable <;> rfl
  · intro w
    cases mutable with
    | true => rw [ready,TopLevel.assign_head];rfl
    | false => rw [ready,TopLevel.immutable];rfl

theorem redeclared (k : Key) (a b : Nat) :
    create false k none = some (installed k .undef) ∧
    LexicalDynamic.declare (installed k .undef).target k false =
      some (installed k .undef).target ∧
    (installed k .undef).assign (.script false) k (number a) = some (installed k (number a)) ∧
    (installed k (number a)).assign (.script false) k (number b) = some (installed k (number b)) ∧
    (installed k (number b)).read (.script false) k = some (number b) :=
  ⟨created false k none,LexicalDynamic.declare_existing (own _ _) false,
    reassigned ..,reassigned ..,read ..⟩

end JsProof.Test262.LanguageWords
