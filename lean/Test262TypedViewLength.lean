import Test262TypedViewLengthRun
import Test262IteratorAttemptRealm

/-!
Lift the safety tree to every constructor and every resource schedule.
The preflight keeps replay bounded and admits only small integer byte
calculations. It never prunes an outcome of an accepted script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout bufferId targetId target)
open TypedArrayResize (Size)
open TypedArrayFamily (Family Features)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number)
open Resizable (Block)
open KeyedTable.Read (take text word Reader Atom)
open IteratorResize.Read (nat)
open Assignments (ascii)

variable {l : Layout} {b : Block} {x : Option Nat} {ss : List Step} {schedule : List Bool}

theorem Execution.unique {t u v w} (one : Execution l b x ss schedule t v)
    (two : Execution l b x ss schedule u w) : t = u ∧ v = w := by
  induction one generalizing u w with
  | done => cases two;exact ⟨rfl,rfl⟩
  | declare _ ih => cases two with | declare next => exact ih next
  | expect _ _ _ ih => cases two with | expect _ _ next => exact ih next
  | attempt idx run _ ih =>
    cases two with
    | attempt other step next =>
      cases idx.symm.trans other
      cases run.unique step
      exact ih next

def Program.forElement (p : Program) (e : Element) :=
  check (p.layout e) (p.fresh e).maximum (p.fresh e).size none p.instructions

def verify (p : Program) :=
  (p.ready && decide (attempts p.instructions ≤ 8)) &&
  (p.family.elements true).all p.forElement

structure All (p : Program) (e : Element) : Prop where
  initial : Allocated p e
  coverage : Safe (p.layout e) (p.fresh e) none p.instructions

structure Passed (p : Program) : Prop where
  resize : IteratorAttempt.Installed
  ready : p.ready = true ∧ attempts p.instructions ≤ 8
  helper : ∀ (flags : Features) half,
    flags.direct = [.passthrough] ∧ TypedArrayFamily.Visits (All p) (p.family.elements half)

variable {p : Program} {e : Element}

theorem verified : verify p = true ↔ Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all]
  constructor
  · rintro ⟨⟨ok,small⟩,checked⟩
    refine ⟨IteratorAttempt.installed,⟨ok,small⟩,fun flags half =>
      ⟨flags.only_passthrough,TypedArrayFamily.visits_iff.mpr ?_⟩⟩
    intro k mem
    have yes := ((p.family.admitted k half).mp mem).1
    refine ⟨allocated ok k,safe (checked k ?_)⟩
    exact (p.family.admitted k true).mpr ⟨yes,.inl rfl⟩
  · intro ok
    refine ⟨ok.ready,?_⟩
    intro k mem
    exact (TypedArrayFamily.visits_iff.mp (ok.helper ⟨true,true,false⟩ true).2 k mem).coverage.checked

theorem for_schedule (passed : Passed p) (member : p.family.contains e = true)
    (len : schedule.length = attempts p.instructions) :
    ∃ t v, Execution (p.layout e) (p.fresh e) none p.instructions schedule t v ∧
      ∀ t' v', Execution (p.layout e) (p.fresh e) none p.instructions schedule t' v' →
        t = t' ∧ v = v' := by
  have mem := (p.family.admitted e true).mpr ⟨member,.inl rfl⟩
  have all := TypedArrayFamily.visits_iff.mp (passed.helper ⟨true,true,false⟩ true).2 e mem
  obtain ⟨t,v,exec⟩ := all.coverage.runs len
  exact ⟨t,v,exec,fun _ _ other => exec.unique other⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified.mp checked⟩
end JsProof.Test262.TypedViewLength
