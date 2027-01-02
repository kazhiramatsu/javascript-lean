import FlowResizeBatchPath
import Test262TypedRABBatchStage

/-! Reuse the pinned staged source certificate, including the full
body, grouping and both modes. Require all byte orders, constructor
lists and complete command traces. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open TypedRABBatch (Command)
variable {p : TypedRABBatch.Script}

structure Passed (p : TypedRABBatch.Script) : Prop where
  setup : p.context.setup.Ready
  observed : p.commands.any Command.asserts = true
  loop : ∀ le enabled (fn : Objects.Calls Unit) derived, ResizePacket.Batch p.context.setup.initial p.commands
    (language fn derived p.context le) (ForOf.Resize.constructors enabled)

theorem passed_iff : Passed p ↔ TypedRABBatch.Passed p :=
  ⟨fun ok => ⟨ok.setup,ok.observed,
    fun le enabled => (ResizePacket.batch_iff (fun _ => complete_iff ok.setup.size)).mp
      (ok.loop le enabled (fun _ _ _ h => (.typeError,h)) false)⟩,
   fun ok => ⟨ok.setup,ok.observed,
    fun le enabled _ _ => (ResizePacket.batch_iff (fun _ => complete_iff ok.setup.size)).mpr
      (ok.loop le enabled)⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABBatch.readPiece true items source ∧
    TypedRABBatch.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABBatch.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABBatch.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABBatch.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeBatch
