import Test262SmTypedStablePower

/-!
A countermodel to removing all accuracy assumptions on the exponentiation callback. If it supplies zero for this pair, the first three assignments coerce their values before discovering invalid indices, the empty sort finishes and the first assertion receives undefined. This is a mathematical control on the interface, with no claim about a real engine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedStable
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


open Compound.Power (Engine)
open TypedSortStable (cmp grade)

def displaced : Engine := fun _ _ => .ofNat 0

def empty (le : Bool) := atLog (view .int8 0) le []

def Ignored (le : Bool) (i d : Nat) :=
  ∀ (S : Type) (h : Heap S) hook, ElementWrite hook (fromView (empty le))
    (fromHeap (empty le) h) (.ofNat i) (.primitive (cell d))
    (.normal true,fromHeap (empty le) h)

theorem ignored (le : Bool) (i d : Nat) : Ignored le i d := by
  intro S h hook
  refine .done (.scalar rfl rfl) (.invalid ?_)
  intro j valid
  obtain ⟨_,_,n,live,lt⟩ := valid
  change (view .int8 0).length = some n at live
  have size := (SmTypedSet.built .int8 (n:=0) (by decide)).available
  cases Option.some.inj (size.symm.trans live)
  exact Nat.not_lt_zero _ lt

structure Rejected (e : Engine) (i : Nat) (le : Bool) : Prop where
  power : Length e i 0
  allocated : SmTypedSet.Built .int8 0
  first : Ignored le 0 2
  second : Ignored le 1 1
  third : Ignored le 2 0
  sorted : Sorts .int8 0 le grade cmp [] [] [] []
  read : TypedWith.fetches (empty le) 0 .undef
  failed : Harness.same .undef (cell 2) = false

theorem counterexample (hi : i ≤ 10) (le : Bool) : Rejected displaced i le := by
  have ok := TypedSortStable.ordered (xs:=[]) (fun _ h => by cases h)
  obtain ⟨s,t,result⟩ := SmTypedSeries.sorted (e:=.int8) (n:=0) rfl (by decide)
    .nil ok .nil le
  have done : s = [] := by cases result.source.writes; rfl
  cases done
  have done : t = [] := by cases result.returned.writes; rfl
  cases done
  refine ⟨aligned hi (by decide) rfl,result.allocated,ignored le 0 2,ignored le 1 1,ignored le 2 0,result,?_,rfl⟩
  intro S call h fuel
  have small : 0 < 10 := by decide
  have absent : ¬ 0 < (empty le).record.length.getD 0 := by
    change ¬ 0 < (view .int8 0).length.getD 0
    rw [view,result.allocated.available]
    exact Nat.not_lt_zero _
  exact (TypedArrayIndex.missing (TypedSearch.key_proof small).canonical
    (TypedSpan.absent (a:=empty le) small absent) h fuel).2.2 call _

theorem distinct {e i le} (bad : Rejected e i le) (hi : i ≤ stop) :
    ¬ Window e i stop := by
  intro good
  obtain ⟨k,_,a⟩ := good i (Nat.le_refl _) hi
  exact Nat.succ_ne_zero _ (a.2.2.symm.trans bad.power.2.2)

end JsProof.Test262.SmTypedStable
