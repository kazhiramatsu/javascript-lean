import FlowResizeOriginTrial
import Test262TypedRABOriginStage

/-! Keep the staged certificate, including grouping, helper channels,
the outer target loop and the inner source loop. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeOrigin
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (geometry target plan plan_iff)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes)
open ForOf.Resize (scalar observed)
open TypedCtorCopy (readAt)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (Packet unpackCells)
open TypedRABOrigin (Cells)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {le : Bool} {r : Region} {s t : Buffer} {b u : Block}
  {h k : Bytes} {src w : Witness} {n i id : Nat} {xs : Cells} {ys : Packet}
open TypedRABOrigin (Command)
open ForOf.Resize (constructors)
variable {p : TypedRABOrigin.Script}

structure Passed (p : TypedRABOrigin.Script) : Prop where
  setup : p.setup.Ready
  observed : p.commands.any Command.asserts = true
  loop : ∀ le enabled derived,
    ResizePairs.Table (trial p le derived) (Visit p le) (constructors enabled)

theorem passed_iff : Passed p ↔ TypedRABOrigin.Passed p :=
  ⟨fun ok => ⟨ok.setup,ok.observed,
    fun le enabled => (ResizePairs.table_iff (fun _ _ => visit_iff ok.setup.size)
      (fun _ _ => runs)).mp (ok.loop le enabled false)⟩,
   fun ok => ⟨ok.setup,ok.observed,
    fun le enabled _ => (ResizePairs.table_iff (fun _ _ => visit_iff ok.setup.size)
      (fun _ _ => runs)).mpr (ok.loop le enabled)⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABOrigin.readPiece true items source ∧
    TypedRABOrigin.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABOrigin.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABOrigin.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABOrigin.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeOrigin
