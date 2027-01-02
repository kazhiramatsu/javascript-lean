import FlowResizeSetTargetBoundary
import FlowResizePairs

/-! The bare source judgment carries classification observations
for every enabled constructor and a physical trace of all commands. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open IteratorResize (Region extent)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorRegrow (Views)
open TypedRABSetTarget (Packet Command Argument Expected full)
open TypedRABSetSource (toIndex)
open TypedResizeComposition (snapshot snapshot_iff)
variable {e : Element} {r : Region} {le : Bool} {b t : Block} {xs ys p q : Packet}
  {x : Option Nat} {arg : Argument} {exit : Expected} {table : Views}
  {op : Command} {ops : List Command}
open TypedRABSetTarget (begin)
open ForOf.Resize (constructors)
open TypedArrayFamily (visits_iff)
abbrev File := TypedRABSetTarget.Script
variable {file : File}

structure Visit (file : File) (le : Bool) (e : Element) : Prop where
  fullView : (full.view e).offset % e.bytes = 0 ∧
    (full.view e).Fits (file.setup.initial*e.bytes)
  helper : ResizePairs.Classified e
  run : Path file.setup.views e le (begin file.setup)
    (extent e file.setup.initial zeros) file.commands

theorem visit_iff : Visit file le e ↔ TypedRABSetTarget.Visit file le e :=
  ⟨fun v => ⟨v.fullView,ResizePairs.classified_iff.mp v.helper,path_iff.mp v.run⟩,
   fun v => ⟨v.fullView,ResizePairs.classified_iff.mpr v.helper,path_iff.mpr v.trace⟩⟩

def Visits (file : File) (le : Bool) (kinds : List Element) :=
  (∀ derived, Flow.Linear.Observations.Collected (fun e => ResizePairs.classify e derived)
    Objects.TypedArrays.Species.big kinds) ∧
  TypedArrayFamily.Visits (Visit file le) kinds

theorem visits {kinds : List Element} :
    Visits file le kinds ↔ TypedArrayFamily.Visits (TypedRABSetTarget.Visit file le) kinds := by
  rw [Visits,visits_iff,visits_iff]
  constructor
  · exact fun h e m => visit_iff.mp (h.2 e m)
  · intro ok
    exact ⟨fun derived => Flow.Linear.Observations.all.mpr fun e m =>
      Flow.VM.execution_iff.mp ((visit_iff.mpr (ok e m)).helper derived),
      fun e m => visit_iff.mpr (ok e m)⟩

structure Passed (file : File) : Prop where
  setup : file.setup.Ready
  observed : file.commands.any Command.asserts = true
  loop : ∀ le enabled, Visits file le (constructors enabled)

theorem passed_iff : Passed file ↔ TypedRABSetTarget.Passed file :=
  ⟨fun h => ⟨h.setup,h.observed,fun le enabled => visits.mp (h.loop le enabled)⟩,
   fun h => ⟨h.setup,h.observed,fun le enabled => visits.mpr (h.loop le enabled)⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABSetTarget.readPiece true items source ∧
    TypedRABSetTarget.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABSetTarget.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABSetTarget.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABSetTarget.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeSetTarget
