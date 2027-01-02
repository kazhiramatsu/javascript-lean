import FlowResizeZeroLoop

/-! Keep both byte orders and each source/target constructor pair,
including identical constructor overrides. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesComposition (fire dispatches)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open TypedArrayFamily (Visits visits_iff Family)
open ResizeBound (natural natural_iff)
variable {p : TypedRABZero.Program}

theorem roster {P Q : Element → Prop} {xs : List Element}
    (law : ∀ e, P e ↔ Q e) : Visits P xs ↔ Visits Q xs := by
  rw [visits_iff,visits_iff]
  exact forall_congr' fun e => forall_congr' fun _ => law e

structure Passed (p : TypedRABZero.Program) : Prop where
  initial : Trace (natural p.n) () () ()
  original : ∀ le enabled, Visits (fun e => Loop false p.n p.first le e e)
    (Family.numeric.elements enabled)
  overrides : ∀ le enabled, Visits (fun e => Visits (Loop true p.n p.cross le e)
    (Family.numeric.elements enabled)) (Family.numeric.elements enabled)

theorem passed_iff : Passed p ↔ TypedRABZero.Passed p := by
  constructor
  · intro h
    refine ⟨natural_iff.mp h.initial,fun le enabled => ?_,fun le enabled => ?_⟩
    · exact (roster fun _ => loop_iff).mp (h.original le enabled)
    · exact (roster fun _ => roster fun _ => loop_iff).mp (h.overrides le enabled)
  · intro h
    refine ⟨natural_iff.mpr h.initial,fun le enabled => ?_,fun le enabled => ?_⟩
    · exact (roster fun _ => loop_iff).mpr (h.original le enabled)
    · exact (roster fun _ => roster fun _ => loop_iff).mpr (h.overrides le enabled)

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABZero.read true items source ∧
    TypedRABZero.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABZero.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABZero.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABZero.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeZero
