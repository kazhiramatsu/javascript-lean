import Test262IntlLocaleLikelyRows
import Test262Reflexivity

/-!
Reconstruct each appended input. Check that its byte spelling is exactly
the concatenation the source built, validate the new tag and recompute
the operation before using suffix preservation. Empty suffixes also cover
the ordinary direct assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLikely
open Values Objects


open Intl.LocaleLikely

def expanded (c : Check) (tail : String) : Check :=
  if tail = "" then c
  else ⟨c.op,{c.before with rest:=tail},c.expected ++ tail⟩

def accepts (r : Check × String) :=
  let c := expanded r.1 r.2
  decide (c.before.text = r.1.before.text ++ r.2) &&
    decide (c.expected = r.1.expected ++ r.2) &&
    decide (c.before.canonical.base = r.1.before.canonical.base) && c.valid

theorem convert : (comparisons .convert).all accepts = true := by kernel_rfl
theorem remove : (comparisons .remove).all accepts = true := by kernel_rfl
def firstMax := (maximal.take 7).flatMap (repetitions .maximum extras)
def lastMax := (maximal.drop 7).flatMap (repetitions .maximum extras)
def firstMin := (minimal.take 8).flatMap (repetitions .minimum extras)
def lastMin := (minimal.drop 8).flatMap (repetitions .minimum extras)
theorem firstMaxOk : firstMax.all accepts = true := by kernel_rfl
theorem lastMaxOk : lastMax.all accepts = true := by kernel_rfl
theorem firstMinOk : firstMin.all accepts = true := by kernel_rfl
theorem lastMinOk : lastMin.all accepts = true := by kernel_rfl
theorem likely : (comparisons .likely).all accepts = true := by
  rw [comparisons,← List.take_append_drop 7 maximal,← List.take_append_drop 8 minimal,
      List.flatMap_append,List.flatMap_append,List.all_append,List.all_append,List.all_append]
  change ((firstMax.all accepts && lastMax.all accepts) &&
    (firstMin.all accepts && lastMin.all accepts)) = true
  rw [firstMaxOk,lastMaxOk,firstMinOk,lastMinOk]; rfl

structure Expanded (pair : Check × String) : Prop where
  input : (expanded pair.1 pair.2).before.text = pair.1.before.text ++ pair.2
  expected : (expanded pair.1 pair.2).expected = pair.1.expected ++ pair.2
  data : (expanded pair.1 pair.2).before.canonical.base = pair.1.before.canonical.base
  answer : ∀ d, Agrees d pair.1.before.canonical.base →
    ((expanded pair.1 pair.2).answer d).name = pair.1.expected ++ pair.2
  prepared : Proven (expanded pair.1 pair.2)

theorem expand {p v} (h : v ∈ comparisons p) : Expanded v := by
  have all : (comparisons p).all accepts = true := by
    cases p
    · exact convert
    · exact likely
    · exact remove
  have ok := (checked_all ..).mp all v h
  unfold accepts at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,ok.1.2,?_,prove ok.2⟩
  intro d agree
  rw [←ok.1.2] at agree
  have yes := ok.2
  rw [Check.valid,Bool.and_eq_true,decide_eq_true_eq] at yes
  rw [← ok.1.1.2,← yes.2,Check.answer,Check.answer,step,step,sameOp agree]

end JsProof.Test262.IntlLocaleLikely
