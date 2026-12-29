import Test262ArrayBoundaryRead
import ObjectArrayLockedPush

/-!
Every factory uses the shared array-literal, numeric-constructor
and descriptor rules. ForEach ranges over exactly the listed factories.
Only the entry labels reach diagnostic message expressions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBoundary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)


open ArrayLocked (Made)
open Arrays.Locked (Ready)
open Integrity (close)
open Arrays (maxLength)

open Arrays.Locked (realm pushOps request)

def Push.verify (p : Push) :=
  decide (0 < p.factories.length ∧ p.factories.length ≤ maxLength ∧ p.present = .flag false) &&
    p.factories.all (fun f => f.good && decide (f.size < maxLength))

def Push.Test (p : Push) (f : ArrayLocked.Factory) : Prop :=
  ∃ o, Made f o ∧ Ready o f.size ∧
    ∀ {S} (s : S) (call : Calls S),
      let h := realm s (close o)
      Integrity.ordinary.prevent (realm s o) 2 = some (.normal true,h) ∧
      Get call h 2 lengthKey (.object 2) h.nodes.length
        (.normal (.primitive (.number (.ofNat f.size))),h) ∧
      ArrayUpdate.Executes (pushOps call) h (request (.primitive p.value) []) (.typeError,h) 2 ∧
      (close o).own (indexKey f.size) = none

structure Push.Passed (p : Push) : Prop where
  nonempty : 0 < p.factories.length
  expected : p.present = .flag false
  ran : ArrayLocked.Each.Complete p.factories p.Test

theorem Push.sound {p : Push} (ok : p.verify = true) : p.Passed := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  obtain ⟨⟨positive,bound,expected⟩,good⟩ := ok
  refine ⟨positive,expected,ArrayLocked.Each.complete bound ?_⟩
  intro f listed
  obtain ⟨made,small⟩ := Bool.and_eq_true_iff.mp (good f listed)
  obtain ⟨o,valid,ready⟩ := ArrayLocked.constructed f made
  refine ⟨o,valid,ready,?_⟩
  intro S s call
  obtain ⟨exec,got,absent⟩ := ready.single_push (of_decide_eq_true small) s call (.primitive p.value)
  exact ⟨Arrays.Locked.prevented s o,got,exec,absent⟩
end JsProof.Test262.ArrayBoundary
