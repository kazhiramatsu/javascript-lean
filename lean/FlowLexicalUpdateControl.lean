import FlowLexicalUpdateClassic
import FlowLexicalUpdateLoop
import Test262LexicalUpdateCheck

/-!
The callback is checked at arbitrary fresh sites and in every parent
chain, with both strictnesses. Every other lexical cell retains its
previous binding after the TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open LexicalInit (Site Store Chain)
open LexicalInitComposition (access access_eq reserve install install_eq)
open ForOf.Lexical (Atom num)
open LexicalUpdate (active numeric Computes)
variable {i : Site} {env : Chain} {s t : Store}
open LexicalUpdate (slots array current initialValue iterator noCall Counts totals)
open ForOf.Sparse (realm)
variable {a b c : Nat} {iterate : Bool} {counts : Counts}
variable {p : LexicalUpdate.Program}


def control (strict : Bool) (i : Site) (env : Chain) (s : Store) : LexicalUpdate.Program → Prop
  | .classic a n =>
    ClassicForComposition.Execution (machine strict i env a n) [] 1 (some s)
      ⟨.increment,.raised .typeError,some (active i true (num a) s)⟩
  | .enumeration iterate a b c =>
    Trace (SparseArray.literal (some 1) (slots a b c)) s (array a b c) s ∧
    (if iterate then
      Trace (AnnexIteration.pull .direct (array a b c) 0) (realm (array a b c))
        (.value (num a)) (realm (array a b c))
    else Trace (enumerate (Objects.ForIn.start 0)) (realm (array a b c))
      (.emit [48] current) (realm (array a b c))) ∧
    ∀ counts, Trace (loop strict iterate a b c i env counts) s
      (env,.raised .typeError,totals iterate counts) (active i true (initialValue iterate a) s)

theorem control_iff {strict : Bool} :
    control strict i env s p ↔ p.control strict i env s := by
  cases p with
  | classic => exact ClassicForComposition.execution_iff (models ..)
  | enumeration iterate a b c =>
    rw [control,LexicalUpdate.Program.control]
    refine and_congr (SparseArray.literal_iff.trans (and_iff_left rfl))
      (and_congr ?_ (forall_congr' fun _ => loop_iff))
    cases iterate with
    | false => exact enumerate_iff
    | true => exact AnnexIteration.pull_iff

def attempt (strict : Bool) (i : Site) (env : Chain) :=
  LexicalInitComposition.expect .typeError (post strict (LexicalInit.bind i true env))

structure Observation (p : LexicalUpdate.Program) (strict : Bool) (i : Site) (env : Chain)
    (s : Store) : Prop where
  loop : control strict i env s p
  trapped : Trace (attempt strict i env) (active i true p.argument s) (.immutable i)
    (active i true p.argument s)
  outer : ∀ j, i ≠ j → Trace (LexicalInitComposition.cell j) (active i true p.argument s)
    (LexicalInit.lookup j s) (active i true p.argument s)

theorem observation_iff {strict : Bool} :
    Observation p strict i env s ↔ LexicalUpdate.Observation p strict i env s := by
  have trap : Trace (attempt strict i env) (active i true p.argument s) (.immutable i)
      (active i true p.argument s) ↔ LexicalInit.throws .typeError
      (LexicalUpdate.attempt p strict i env s) = some (.immutable i,active i true p.argument s) := by
    rw [Trace,trace_iff,attempt,LexicalInitComposition.expect_eq,post_eq,LexicalUpdate.attempt]
  have cell (j : Site) : Trace (LexicalInitComposition.cell j) (active i true p.argument s)
      (LexicalInit.lookup j s) (active i true p.argument s) ↔
      LexicalInit.lookup j (active i true p.argument s) = LexicalInit.lookup j s := by
    rw [Trace,trace_iff,LexicalInitComposition.cell_eq,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl]
  exact ⟨fun h => ⟨control_iff.mp h.loop,trap.mp h.trapped,fun j ne => (cell j).mp (h.outer j ne)⟩,
    fun h => ⟨control_iff.mpr h.control,trap.mpr h.trapped,fun j ne => (cell j).mpr (h.outer j ne)⟩⟩

end JsProof.Test262.LexicalUpdateComposition
