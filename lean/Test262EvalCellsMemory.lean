import Test262EvalGlobalInstall
import Test262WithEvalReference

/-!
A live mutable binding is identified by environment record and name. ES2025 §§9.1.1.1.7 and 19.2.1.3 give only newly created eval bindings the deletion flag. A fixed prior cell must keep its flag when overwritten.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalCells
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)

structure Location where
  frame : Nat
  name : String
  deriving DecidableEq

structure Cell where
  value : V
  deletable : Bool
  deriving DecidableEq

abbrev Memory := List (Location × Cell)

def fetch (k : Location) : Memory → Option Cell
  | [] => none
  | (j,c)::cs => if k = j then some c else fetch k cs

def erase (k : Location) : Memory → Memory
  | [] => []
  | (j,c)::cs => if k = j then erase k cs else (j,c)::erase k cs

def put (k : Location) (c : Cell) (m : Memory) : Memory := (k,c)::erase k m

theorem erased (k : Location) (m : Memory) : fetch k (erase k m) = none := by
  induction m with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨j,c⟩ := pair
    by_cases same : k = j
    · rw [erase,ite_eq_left same,ih]
    · rw [erase,ite_eq_right same,fetch,ite_eq_right same,ih]

theorem unaffected {k j : Location} (ne : j ≠ k) (m : Memory) :
    fetch j (erase k m) = fetch j m := by
  induction m with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨a,v⟩ := pair
    by_cases same : k = a
    · subst a
      rw [erase,ite_eq_left rfl,fetch,ite_eq_right ne,ih]
    · rw [erase,ite_eq_right same,fetch,fetch,ih]

theorem updated (k c m) : fetch k (put k c m) = some c := by
  rw [put,fetch,ite_eq_left rfl]

theorem frame {k j : Location} (ne : j ≠ k) (c m) :
    fetch j (put k c m) = fetch j m := by
  rw [put,fetch,ite_eq_right ne,unaffected ne]

def assign (k : Location) (v : V) (m : Memory) : Option Memory := do
  let c ← fetch k m
  pure (put k {c with value := v} m)

def remove (k : Location) (m : Memory) : Option (Bool × Memory) := do
  let c ← fetch k m
  pure (if c.deletable then (true,erase k m) else (false,m))

/-- A var with no initializer leaves an existing cell untouched. A function
declaration assigns its new function object to an existing mutable cell.
A missing declaration in eval is both mutable and deletable. -/
def install (k : Location) (value : Option V) (m : Memory) :=
  match fetch k m with
  | none => put k ⟨value.getD .undef,true⟩ m
  | some prior =>
    match value with
    | none => m
    | some v => put k {prior with value := v} m

theorem fresh {k m} (empty : fetch k m = none) (value) :
    let t := install k value m
    fetch k t = some ⟨value.getD .undef,true⟩ ∧
      remove k t = some (true,erase k t) ∧ fetch k (erase k t) = none ∧
      ∀ j, j ≠ k → fetch j (erase k t) = fetch j m := by
  dsimp only
  rw [install,empty]
  refine ⟨updated ..,?_,erased ..,fun _ ne => (unaffected ne _).trans (frame ne _ _)⟩
  rw [remove,updated]
  rfl

theorem prior_var {k m c} (had : fetch k m = some c) : install k none m = m := by
  rw [install,had]

theorem prior_function {k m c} (had : fetch k m = some c) (v) :
    fetch k (install k (some v) m) = some ⟨v,c.deletable⟩ := by
  rw [install,had]
  exact updated ..

theorem assignment {k m c} (had : fetch k m = some c) (v) :
    ∃ t, assign k v m = some t ∧ fetch k t = some ⟨v,c.deletable⟩ ∧
      ∀ j, j ≠ k → fetch j t = fetch j m :=
  ⟨_,repack had rfl,updated ..,fun _ ne => frame ne _ _⟩

theorem fixed {k m old} (had : fetch k m = some ⟨old,false⟩) (v) :
    let t := install k (some v) m
    remove k t = some (false,t) := by
  dsimp only
  rw [remove,prior_function had]
  rfl

end JsProof.Test262.EvalCells
