import Test262MethodCatch

/-! Only the actual source root selects an intrinsic family. Selection
precedes any use of the expected length, construction result or count.
The helper-specific action is isolated from scripts without the include. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MethodFacts
open Values (Number)
open Properties (Method Table)
open Constructors (Library Path Binds EvaluateNew)

inductive Action where
  | prototype
  | construct (alias : String) (handler : Handler)
  | assertThrows (alias : String)
  | enumerate (count : Nat)
  | remove
  | arity (count : Nat)
  | write (expected : Option Nat)
  deriving Repr, Lean.ToExpr

def Action.helper : Action → Bool
  | .write _ => true
  | _ => false

def Action.check (entry : Method) : Action → Bool
  | .prototype | .remove | .assertThrows _ | .write none => true
  | .construct _ handler => handler.check
  | .enumerate n => decide (n = 0)
  | .arity n | .write (some n) => decide (entry.length = n)

def Action.Verified (table : Table) (path : Path) (entry : Method) : Action → Prop
  | .prototype => NoPrototype entry
  | .construct alias handler =>
    (∀ now start, EvaluateNew table now (attempt path alias) start .typeError start) ∧ handler.Passed
  -- assert.throws checks the exact native error, without an instanceof test.
  | .assertThrows alias =>
    ∀ now start, EvaluateNew table now (attempt path alias) start .typeError start
  | .enumerate n => Hidden entry ∧ n = 0
  | .remove => Deleted entry
  | .arity n => entry.length = n
  | .write expected => Readonly entry ∧ expected.getD entry.length = entry.length

theorem checked {a : Action} {entry : Method} {table : Table} {path : Path}
    (bind : Binds table path.names entry) (ok : a.check entry = true) :
    a.Verified table path entry := by
  cases a with
  | prototype => exact no_prototype _
  | construct alias handler => exact ⟨cannot_construct bind alias,caught ok⟩
  | assertThrows alias => exact cannot_construct bind alias
  | enumerate => exact ⟨hidden _,of_decide_eq_true ok⟩
  | remove => exact deleted _
  | arity n => exact of_decide_eq_true (p:=entry.length = n) ok
  | write expected =>
    cases expected with
    | none => exact ⟨unchanged _,rfl⟩
    | some n => exact ⟨unchanged _,(of_decide_eq_true (p:=entry.length = n) ok).symm⟩

structure Program where
  path : Path
  action : Action
  deriving Repr, Lean.ToExpr

def resolve (lib : Library) (p : Program) :=
  Constructors.lookup (lib p.path.root) p.path.names

theorem path_only (lib : Library) (path : Path) (first second : Action) :
    resolve lib ⟨path,first⟩ = resolve lib ⟨path,second⟩ := rfl

def check (lib : Library) (helper : Bool) (p : Program) :=
  match resolve lib p with
  | none => false
  | some entry => decide (p.action.helper = helper) && decide (entry.length ≤ 2^53) &&
      p.action.check entry

def Verified (lib : Library) (helper : Bool) (p : Program) : Prop :=
  let table := lib p.path.root
  p.action.helper = helper ∧ ∃ entry, Binds table p.path.names entry ∧ entry ∈ table ∧
    (projection entry).node 2 = some (fn entry) ∧
    (fn entry).own lengthKey = some (desc entry) ∧
    (Number.ofNat entry.length).finiteUnits = some (false,entry.length*2^1074) ∧
    (∀ call : Objects.Calls Unit, Objects.Get call (projection entry) 2 lengthKey
      (.object 2) 1 (.normal (value entry),projection entry)) ∧
    p.action.Verified table p.path entry

theorem verified (ok : check lib helper p = true) : Verified lib helper p := by
  rw [check] at ok
  cases hit : resolve lib p with
  | none => rw [hit] at ok;cases ok
  | some entry =>
    rw [hit] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨right,small⟩,passed⟩ := ok
    have located := Constructors.lookup_iff.mp hit
    obtain ⟨node,own⟩ := materialized entry
    exact ⟨right,entry,located,located.member.1,node,own,length_exact small,
      read_length node own,checked located passed⟩

end JsProof.Test262.MethodFacts
