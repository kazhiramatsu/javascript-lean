import Test262TypedArrayDeleteLoop

/-! Constructor visits, repeated shared setup and script modes. The
proof of a strict execution and that of a sloppy execution use the
same program, sources and byte setup. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDelete
open Objects TypedArrays
open TypedArrayOrdinary (Store)
open TypedArrayIndex (Prepared)
open TypedArrayFamily (Features Factory Visits)

def Program.factories (p : Program) : TypedArrayOrdinary.Program :=
  ⟨[],p.keys,p.sample,p.sweep,[]⟩

def Iteration (p : Program) (h : Store) (strict little : Bool) (f : Factory) (k : Element) :=
  ∃ mem, Prepared p.sample k (p.factories.effective f) little mem ∧
    Swept p (p.sample.snapshot k (p.factories.effective f) little mem) h strict p.keys

structure Verified (strict : Bool) (p : Program) : Prop where
  valid : p.sample.check = true
  runs : ∃ h, Entered p h ∧ ∀ (flags : Features) (half little : Bool) (f : Factory),
    f ∈ p.factories.options flags →
    Visits (Iteration p h strict little f) (p.sample.family.elements half)

def check (strict : Bool) (p : Program) :=
  p.sample.check && match enter p with
    | some h => batch p h strict p.keys
    | none => false

theorem first (p : Program) :
    Factory.passthrough ∈ p.factories.options ⟨false,false,false⟩ := by
  rw [TypedArrayOrdinary.Program.options]
  cases p.factories.sweep with
  | true => exact .head _
  | false => exact TypedArrayIndex.first_factory _

theorem verified_iff : check strict p = true ↔ Verified strict p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨valid,ok⟩
    cases entered : enter p with
    | none => rw [entered] at ok;cases ok
    | some h =>
      rw [entered] at ok
      refine ⟨valid,h,entered_iff.mp entered,?_⟩
      intro flags half little f chosen
      apply TypedArrayFamily.visits_iff.mpr
      intro k member
      obtain ⟨mem,ready⟩ :=
        TypedArrayIndex.prepared valid member (TypedArrayOrdinary.selected chosen) little
      exact ⟨mem,ready,(swept_iff (p := p) ready).mp ok⟩
  · rintro ⟨valid,h,entered,runs⟩
    rw [entered_iff.mpr entered]
    obtain ⟨_,_,_,ready,done⟩ := TypedArrayFamily.visits_nonempty
      (runs ⟨false,false,false⟩ true false .passthrough (first p))
    exact ⟨valid,(swept_iff (p := p) ready).mpr done⟩

end JsProof.Test262.TypedArrayDelete
