import FlowResizeMapSpeciesExecute

/-! Each loop keeps all byte orders and both constructor rosters. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeMapSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open IteratorResizeCallback (concrete normalize emitted)
open TypedRABMapSpecies (Scenario Memory callback initial load event shape)
open Objects.ArrayCallback (Trail)
open TypedArrayResize (format)
open Flow.Callback.Typed (Supports)
variable {e : Element} {le big d : Bool} {r : Scenario}
  {b t : Block} {i : Nat} {out : Trail TypedRABMapSpecies.State} {v : V}
open TypedArrayFamily (Visits visits_iff)

def Passed (p : TypedRABMapSpecies.Program) := p.loops ≠ [] ∧
  ∀ r ∈ p.loops, ∀ le enabled,
    Visits (fun e => ∃ b t out, Executed r e le b t out) (ForOf.Resize.constructors enabled)

theorem passed_iff {p : TypedRABMapSpecies.Program} : Passed p ↔ TypedRABMapSpecies.Passed p := by
  refine and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_)
  rw [visits_iff,visits_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => executed_iff

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABMapSpecies.read true items source ∧
    TypedRABMapSpecies.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABMapSpecies.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABMapSpecies.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABMapSpecies.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeMapSpecies
