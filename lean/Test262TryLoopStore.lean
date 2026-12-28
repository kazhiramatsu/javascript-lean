import Test262TryLoopTrace
import NumberPrecision
import Test262RuntimeLex

/-!
The Script store separates catch parameters from global vars. New var assignments shadow earlier writes. Local catch bindings are passed to a single continuation. Integer operations stay within exact binary64 bounds. Multiplication uses positive factors to exclude negative zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
open JsProof.Values (Text Number)
open TryFlow (Outcome Action)

inductive Slot where
  | i | c (n : Nat) | x (n : Nat) | fin (n : Nat)
  deriving DecidableEq, Lean.ToExpr

inductive Parameter where
  | e | err | er1 | er2 | ex1
  deriving DecidableEq, Lean.ToExpr

inductive Value where
  | undef | integer (z : Int) | text (s : Text) | reference | failure
  deriving DecidableEq, Lean.ToExpr

abbrev Scope := List (Parameter × Value)

def lookup {K : Type} [DecidableEq K] (key : K) : List (K × Value) → Option Value
  | [] => none
  | (k,v)::rest => if key = k then some v else lookup key rest

theorem here {K : Type} [DecidableEq K] (key : K) (v : Value) (rest) :
    lookup key ((key,v)::rest) = some v := by rw [lookup,ite_eq_left rfl]

theorem other {K : Type} [DecidableEq K] {a b : K} (ne : a ≠ b) (v : Value) (rest) :
    lookup a ((b,v)::rest) = lookup a rest := by rw [lookup,ite_eq_right ne]

def enter : Option Parameter → Value → Scope → Scope
  | none,_,scope => scope
  | some name,v,scope => (name,v)::scope

theorem shadow (scope : Scope) (k : Parameter) (x y : Value) :
    lookup k (enter (some k) y (enter (some k) x scope)) = some y ∧
    lookup k (enter (some k) x scope) = some x :=
  ⟨here ..,here ..⟩

structure Store where
  writes : List (Slot × Value) := []
  tries : Nat := 0
  caught : Nat := 0
  finalized : Nat := 0
  compared : Nat := 0
  failed : Nat := 0

def Store.put (s : Store) (k : Slot) (v : Value) := {s with writes := (k,v)::s.writes}
def Store.get (s : Store) (k : Slot) := lookup k s.writes

theorem read_back (s : Store) (k : Slot) (v : Value) : (s.put k v).get k = some v :=
  here ..

inductive Ref where
  | global (k : Slot)
  | localName (k : Parameter)
  deriving Lean.ToExpr

def Ref.read (scope : Scope) (s : Store) : Ref → Option Value
  | .global k => s.get k
  | .localName k => lookup k scope

inductive Op where
  | assign | add | sub | mul | inc
  deriving Lean.ToExpr, DecidableEq

def Op.value (n x : Int) : Op → Int
  | .assign => x
  | .add => n+x
  | .sub => n-x
  | .mul => n*x
  | .inc => n+1

def fits (x : Int) := decide (x.natAbs ≤ 2^53)

def Accurate (x : Int) := (Number.ofInt x).finiteUnits = some (decide (x < 0),x.natAbs * 2^1074)

def checked (op : Op) (n x : Int) :=
  fits n && fits x && fits (op.value n x) && (op != .mul || decide (0 < x))

theorem operands {op n x} (h : checked op n x = true) :
    Accurate n ∧ Accurate x ∧ Accurate (op.value n x) ∧ (op = .mul → 0 < x) := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  refine ⟨Number.int_exact (of_decide_eq_true h.1.1.1),
    Number.int_exact (of_decide_eq_true h.1.1.2),Number.int_exact (of_decide_eq_true h.1.2),?_⟩
  intro eq
  subst op
  exact of_decide_eq_true h.2

def Store.integer (s : Store) (k : Slot) : Option Int := do
  let .integer n ← s.get k | none
  pure n

def assign (k : Slot) (op : Op) (x : Int) (s : Store) : Option (Outcome Store Value) := do
  let n ← s.integer k
  guard (checked op n x)
  let v := op.value n x
  pure (.normal (some (.integer (if op = .inc then n else v))),s.put k (.integer v))

theorem assigned {k op x s out} (ran : assign k op x s = some out) :
    ∃ n, s.integer k = some n ∧ Accurate n ∧ Accurate x ∧ Accurate (op.value n x) ∧
    out.2.get k = some (.integer (op.value n x)) := by
  obtain ⟨n,known,h⟩ := GeneratorMeta.unpack ran
  obtain ⟨_,ok,h⟩ := GeneratorMeta.unpack h
  cases h
  have good := operands (GeneratorMeta.guarded ok)
  exact ⟨n,known,good.1,good.2.1,good.2.2.1,read_back ..⟩

def update (k : Option Slot) (s : Store) : Option Store :=
  match k with
  | none => some s
  | some key => (assign key .inc 1 s).map Prod.snd

end JsProof.Test262.TryLoop
