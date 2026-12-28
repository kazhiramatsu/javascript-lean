import Test262WhileGuardLaws
import Test262GeneratorMetaSyntax

/-!
Abrupt tests and statements. StatementList preserves the previous value only on empty completions. A throwing IIFE is handled uniformly for every body, including unresolvable assignment targets in strict code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileAbrupt
open WhileLoop (Code Execution)
open ForOf (Scalar Fault Exit)
open GeneratorMeta (ascii)
open JsProof.Values (Text)

structure Store where
  before : Option Scalar := some .undef
  after : Scalar := .undef
  tests : Nat := 0
  calls : Nat := 0
  deriving DecidableEq

def reference := Fault.thrownRecord (ascii "ReferenceError")
def sentinel := Fault.test none

def first (v : Scalar) (s : Store) : Store := {s with before := some v}
def second (v : Scalar) (s : Store) : Store := {s with after := v}
def read (s : Store) : Store := {s with tests := s.tests + 1}
def invoked (s : Store) : Store := {read s with calls := s.calls + 1}

abbrev Command := Store → Exit × Store

def next (left right : Command) : Command := fun s =>
  match left s with
  | (.normal old,t) =>
    let (e,u) := right t
    (e.fill old,u)
  | out => out

def assignment (v : Scalar) : Command := fun s => (.normal (some v),first v s)
def declaration (v : Scalar) : Command := fun s => (.normal none,first v s)
def tailWrite (v : Scalar) : Command := fun s => (.normal (some v),second v s)
def unknown : Command := fun s => (.raised reference,s)
def stop : Command := fun s => (.stop none none,s)
def breaking (v : Scalar) (tail : Command) : Command :=
  next (assignment v) (next stop tail)

theorem skipped (v : Scalar) (tail : Command) (s : Store) :
    breaking v tail s = (.stop none (some v),first v s) := rfl

theorem retained (v : Scalar) (s : Store) :
    next (declaration v) unknown s = (.raised reference,first v s) := rfl

def missing : ClassicFor.Action Store JsProof.Objects.Value :=
  fun s => (.error reference,read s)

def immediate (n : Nat) : ClassicFor.Action Store JsProof.Objects.Value :=
  fun s => (.error (.thrownNumber n),invoked s)

def truth (b : Bool) : JsProof.Objects.Value := .primitive (.flag b)

def same (a b : Scalar) := Harness.strict a.datum b.datum

def equal (a b : Scalar) : ClassicFor.Action Store JsProof.Objects.Value :=
  fun s => (.ok (truth (same a b)),read s)

/-- Used only before a throwing body. Hoisting has introduced x with
value undefined and the right operand is a Number. Neither operand can
be a String, object or Boolean. -/
def different (n : Nat) : ClassicFor.Action Store JsProof.Objects.Value :=
  fun s => (.ok (truth (!same (s.before.getD .undef) (.num n))),read s)

def literal (v : Scalar) : ClassicFor.Action Store JsProof.Objects.Value :=
  fun s => (.ok (.primitive v.datum),read s)

theorem missing_after (v : Scalar) (s : Store) :
    Execution .post ⟨missing,assignment v⟩ [] 1 s
      ⟨.test,.raised reference,read (first v s)⟩ :=
  WhileLoop.post_throw (e := .normal (some v)) (t := first v s) rfl rfl rfl

theorem before_every_body (n : Nat) (b : Command) (s : Store) :
    Execution .pre ⟨immediate n,b⟩ [] 1 s
      ⟨.test,.raised (.thrownNumber n),invoked s⟩ :=
  WhileLoop.test_throw rfl

theorem body_exception (g : ClassicFor.Action Store JsProof.Objects.Value)
    (v : Scalar) (s : Store) :
    Execution .post ⟨g,next (declaration v) unknown⟩ [] 0 s
      ⟨.body,.raised reference,first v s⟩ :=
  WhileLoop.post_exit (e := .raised reference) rfl rfl

theorem hoisted (n : Nat) (v : Scalar) :
    Execution .pre ⟨different n,next (declaration v) unknown⟩ [] 1 {}
      ⟨.body,.raised reference,first v (read {})⟩ :=
  (WhileLoop.shifted (a := truth true) (t := read {}) rfl rfl).mpr (body_exception _ _ _)

theorem post_break (g : ClassicFor.Action Store JsProof.Objects.Value)
    (v : Scalar) (tail : Command) (s : Store) :
    Execution .post ⟨g,breaking v tail⟩ [] 0 s
      ⟨.body,.stop none (some v),first v s⟩ :=
  WhileLoop.post_exit (e := .stop none (some v)) (skipped v tail s) rfl

theorem pre_break {a b : Scalar} (eq : same a b = true)
    (v : Scalar) (tail : Command) (s : Store) :
    Execution .pre ⟨equal a b,breaking v tail⟩ [] 1 s
      ⟨.body,.stop none (some v),first v (read s)⟩ := by
  have test : equal a b s = (.ok (truth true),read s) := by rw [equal,eq]
  exact (WhileLoop.shifted test rfl).mpr (post_break _ _ _ _)

end JsProof.Test262.WhileAbrupt
