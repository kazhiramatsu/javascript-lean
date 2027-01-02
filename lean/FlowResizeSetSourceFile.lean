import FlowResizeSetSourceTrial

/-! The old file judgment is equivalent to a visit with detailed
physical actions and the two complete classification loops. The
certificate supplies the additional row-by-row check in Verified. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open TypedRABSetSource (begin Command)
open ResizePairs (Classified classified_iff pair matched)
open TypedArrayResize (format)
open Flow.Linear (isolate isolate_iff)
open IteratorResizeCallback (emitted)
open ForOf.Resize (constructors)
variable {p : File} {derived : Bool}

def classify (p : File) (fixed derived : Bool) (d e : Element) :=
  setup p fixed derived d e (.done ())

theorem classified (small : p.setup.initial ≤ 8) (ok : Visit p fixed le d e) :
    Runs machine (classify p fixed derived d e) () (decide (big d = big e)) () := by
  obtain ⟨_,ready,_⟩ := ok
  exact start_runs small ready (fun _ => .done)

structure Passed (p : File) : Prop where
  setup : p.setup.Ready
  observed : p.commands.any Command.asserts = true
  loop : ∀ le enabled fixed derived,
    ResizePairs.Table (classify p fixed derived) (Visit p fixed le) (constructors enabled)

theorem passed_iff : Passed p ↔ TypedRABSetSource.Passed p :=
  ⟨fun ok => ⟨ok.setup,ok.observed,
    fun le enabled fixed => (ResizePairs.table_iff (fun _ _ => visit_iff)
      (fun _ _ => classified ok.setup.size)).mp (ok.loop le enabled fixed false)⟩,
   fun ok => ⟨ok.setup,ok.observed,
    fun le enabled fixed _ => (ResizePairs.table_iff (fun _ _ => visit_iff)
      (fun _ _ => classified ok.setup.size)).mpr (ok.loop le enabled fixed)⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABSetSource.readPiece true items source ∧
    TypedRABSetSource.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABSetSource.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABSetSource.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABSetSource.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeSetSource
