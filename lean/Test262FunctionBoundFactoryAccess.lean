import Test262FunctionBoundFactoryInput

/-! Harness compareArray on dense numeric inputs checks the exact length first and then each element in order using SameValue. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def compares (h : Memory) (i : Nat) (k : Key) (n : Nat) : Bool :=
  match Indexed.read h i k with
  | some v => Test262.Properties.same v (num n)
  | none => false

def Reads (h : Memory) (i : Nat) (k : Key) (n : Nat) :=
  Get dispatch h i k (.object i) h.nodes.length (.normal (num n),h)

theorem matched {h i k n} (ok : compares h i k n = true) : Reads h i k n := by
  unfold compares at ok
  cases seen : Indexed.read h i k with
  | none => rw [seen] at ok; cases ok
  | some v =>
    rw [seen] at ok
    have eq : v = num n := (Test262.Properties.same_iff _ _).mp ok
    subst v
    exact Indexed.get_data seen dispatch

def cells (h : Memory) (i : Nat) : Nat → List Nat → Bool
  | _,[] => true
  | k,n::ns => compares h i (Assign.indexKey k) n && cells h i (k+1) ns

inductive Elements (h : Memory) (i : Nat) : Nat → List Nat → Prop where
  | done : Elements h i k []
  | more : Reads h i (Assign.indexKey k) n → Elements h i (k+1) ns → Elements h i k (n::ns)

def agree (h : Memory) (i : Nat) (xs : List Nat) :=
  compares h i lengthKey xs.length && cells h i 0 xs

def Agrees (h : Memory) (i : Nat) (xs : List Nat) :=
  Reads h i lengthKey xs.length ∧ Elements h i 0 xs

theorem agrees {h i xs} (ok : agree h i xs = true) : Agrees h i xs := by
  obtain ⟨len,rest⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨matched len,?_⟩
  clear len ok
  generalize 0 = k at *
  induction xs generalizing k with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp rest
    exact .more (matched one) (ih (k+1) more)

end JsProof.Test262.FunctionBoundFactory
