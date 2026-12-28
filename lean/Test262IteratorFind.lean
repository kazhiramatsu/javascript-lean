import Test262IteratorFindObserve

/-!
Each source call is observed before the next one begins. Resetting
the local projection is valid here because the later block overwrites
its result or binds new arrays before any read. Rejected predicate
objects have no effects. The Script mode controls OrdinaryCallBindThis.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCells (State Memory Elements Observation)
open IteratorCells.Read (Atoms array declaration binding value)
open IteratorBuild.Read (small equal expected same)
open IteratorCopy.Read (endAssertion closeCall)
open IteratorCells.Id (source control global mapFn)
open IteratorCells (plain literal realm bad)
open IteratorMutate (setValue put)
open ArrayCallback (Invocation Trail)


def Program.check (p : Program) (mode : Bool) :=
  !p.cases.isEmpty && p.cases.all (Case.check mode)

def Program.both (p : Program) := p.check false && p.check true

def Passed (mode : Bool) (p : Program) : Prop :=
  p.cases ≠ [] ∧ ∀ c ∈ p.cases, ∃ out, Checked mode c out

theorem check_iff {p : Program} {m : Bool} :
    p.check m = true ↔ Passed m p := by
  rw [Program.check,Bool.and_eq_true,Values.checked_all,Passed]
  constructor
  · rintro ⟨nonempty,all⟩
    refine ⟨?_,fun c mem => case_iff.mp (all c mem)⟩
    intro nil;rw [nil] at nonempty;cases nonempty
  · rintro ⟨nonempty,all⟩
    refine ⟨?_,fun c mem => case_iff.mpr (all c mem)⟩
    cases cases : p.cases with
    | nil => exact False.elim (nonempty cases)
    | cons => rfl

theorem both_iff {p : Program} :
    p.both = true ↔ ∀ m, Passed m p := by
  rw [Program.both,Bool.and_eq_true,check_iff,check_iff]
  exact ⟨fun ok m => by cases m;exact ok.1;exact ok.2,fun all => ⟨all false,all true⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,both_iff.mp checked mode⟩
end JsProof.Test262.IteratorFind
