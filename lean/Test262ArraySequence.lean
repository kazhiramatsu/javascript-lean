import Test262ArraySequenceArguments

/-!
The loop counter is a Script var in an ordinary projected global
environment. The body state includes the separate result or k binding.
The source cannot observe any unrelated global property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySequence
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorBuild.Id (root arrayProto arrayCtor)
open ArrayOf (initial globalId)
open Assign (lengthKey indexKey)
open CountedLoop (Declared Runs Finished Along value)
open TopLevel (Env)
open Arrays

def CreatedAndChecked (ctor : Bool) (xs : List Nat) (n : Nat) (want : Bool) :=
  ∃ i t, Called initial (actual xs) ctor (assembled xs) i t ∧
    ∀ strict, ∃ beginEnv finalEnv,
      Declared start counter strict 0 beginEnv ∧
      Runs strict counter n (Body (assembled xs)) 0 beginEnv none finalEnv (some want) ∧
      Finished start counter strict n finalEnv

def SparseChecks (n m : Nat) :=
  (∀ i, i < maxLength → Search initial arrayProto (indexKey i) 2 none) ∧
  (∀ strict, Powers.Both start counter (some arrayProto) strict n m)

def Program.conditions : Program → Prop
  | .items _ xs n b => 2 ≤ xs.length ∧ xs.length ≤ maxLength ∧ n ≤ xs.length ∧
      currentResult xs n = some b
  | .constructor b => b = true
  | .powers n m => n ≤ 32 ∧ 0 < m ∧ m ≤ n

def Program.execution : Program → Prop
  | .items c xs n b => CreatedAndChecked c xs n b
  | .constructor b => Probe b
  | .powers n m => SparseChecks n m

theorem Program.executes {p : Program} (ok : p.conditions) : p.execution := by
  cases p with
  | constructor b => exact probe_iff.mp ok
  | items c xs n b =>
    obtain ⟨many,small,within,last⟩ := ok
    obtain ⟨i,t,done⟩ := call c (populated many small)
    refine ⟨i,t,done,?_⟩
    intro strict
    have fit := Nat.le_trans within (Nat.le_trans small (by decide : maxLength ≤ 2^53))
    obtain ⟨a,z,declared,loop,finish⟩ := (checked small within).fresh strict fit
      (env:=start) (key:=counter) rfl rfl rfl
    rw [last] at loop
    exact ⟨a,z,declared,loop,finish⟩
  | powers n m =>
    obtain ⟨size,_,reads⟩ := ok
    exact ⟨fun _ => no_setter,fun strict =>
      Powers.both (some arrayProto) strict size reads rfl rfl rfl⟩

def Program.check : Program → Bool
  | .items _ xs n b => decide (2 ≤ xs.length ∧ xs.length ≤ maxLength ∧ n ≤ xs.length ∧
      currentResult xs n = some b)
  | .constructor b => b
  | .powers n m => decide (n ≤ 32 ∧ 0 < m ∧ m ≤ n)

theorem checked_iff (p : Program) : p.check = true ↔ p.conditions := by
  cases p with
  | constructor => exact Iff.rfl
  | _ => exact decide_eq_true_iff

def verify (helper : Bool) (p : Program) := decide (p.helper = helper) && p.check
def Passed (helper : Bool) (p : Program) := p.helper = helper ∧ p.conditions ∧ p.execution

variable {helper : Bool} {p : Program}

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,checked_iff]
  exact ⟨fun h => ⟨h.1,h.2,Program.executes h.2⟩,fun h => ⟨h.1,h.2.1⟩⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verify_iff.mp checked⟩
end JsProof.Test262.ArraySequence
