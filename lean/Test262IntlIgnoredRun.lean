import Test262IntlIgnoredRead
import Test262IntlConstructionCalls
import ObjectArrayDenseTrace

/-!
The helper includes the optional trio in this realm. Their successful
constructor calls do not license direct calls. The proof covers every
visited callback under both possible legacy constructor modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIgnored
open Values Objects


open Intl.Ignored
open ArrayCallback.Dense (buffer)

def rows (p : Program) := roster.flatMap fun s => (variants p s).map (fun n => (s,n))
def expected (p : Program) := if p = Target.collator then 9 else 7
def verify (p : Program) :=
  decide (roster.map Owner.service = IntlConstruction.roster) && decide ((rows p).length = expected p)

def callbacks := roster.map exposed
def Iterates :=
  ∀ fn (predicate : Objects.Value → Bool), callbacks.all predicate = true →
    let (i,h) := home.allocate (buffer none callbacks)
    ArrayCallback.Executes (ArrayCallback.Dense.ops calls fn predicate) h
      (ArrayCallback.Dense.request i fn)
      ⟨.normal .undef,h,ArrayCallback.Dense.events i fn 0 callbacks⟩

theorem iterates : Iterates := by
  intro fn p all
  exact ArrayCallback.Dense.executes calls fn (home.node_allocate (buffer none callbacks)) (by decide) all

structure Compared (s : Owner) (t : Target) (useNew : Bool) : Prop where
  initial : Bound s
  selected : useNew = true ∨ s ∈ both
  returned : Returned t s
  invocation : ∀ enabled id,
    invokeAt s enabled id useNew .undef home = some (.normal (.object 16),first s) ∧
    invokeAt t.owner enabled id false (.object 16) (first s) =
      some (.normal (.object 17),second s t.owner)

theorem compared {s t useNew} (mem : useNew ∈ variants t s) : Compared s t useNew := by
  obtain ⟨inc,eligible⟩ := reached mem
  have active := returned inc
  exact ⟨bound s,eligible,active,fun enabled id => ⟨(bound s).value _ _ _ eligible,active.fresh ..⟩⟩

structure Passed (p : Program) : Prop where
  helper : roster.map Owner.service = IntlConstruction.roster
  count : (rows p).length = expected p
  visits : Iterates
  typed : ∀ s ∈ roster, Bound s
  asserts : ∀ s ∈ roster, ∀ viaNew ∈ variants p s, Compared s p viaNew

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2,iterates,fun s _ => bound s,fun _ _ _ mem => compared mem⟩
end JsProof.Test262.IntlIgnored
