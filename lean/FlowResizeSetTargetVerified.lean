import FlowResizeSetTargetFile
import FlowTypedArrayVisits

/-! Every original staged certificate checks the logical row after
each command. Reconstruct its synchronized physical execution and
compile the complete constructor loop, including its visit order. -/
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

open Flow.Linear (isolate isolate_iff)
open TypedArrayVisits (visit visit_iff)
variable {file : File}

def Synchronized (file : File) (le : Bool) (e : Element) :=
  ∃ q t, Checked file.setup.views e le (begin file.setup)
    (extent e file.setup.initial zeros) file.commands q t

def trial (file : File) (e : Element) : Code Unit Unit :=
  (ResizePairs.classify e false).bind fun _ =>
  (isolate (begin file.setup)
    (Flow.Series.compile (command file.setup.views) file.commands)).bind fun _ =>
      .done ()

theorem trial_iff (small : file.setup.initial ≤ 8) (classified : ResizePairs.Classified e) :
    Trace (trial file e) () () () ↔ Synchronized file le e := by
  have scene : Scene e le (begin file.setup) (extent e file.setup.initial zeros) :=
    snapshot_iff.mpr (IteratorResizeEdit.transfer (IteratorStable.empty_image e le small))
  rw [Trace,Flow.VM.execution_iff,trial,Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨⟩,_,rest⟩
    obtain ⟨⟨⟨⟩,q⟩,⟨⟩,body,_⟩ := Runs.bind_iff.mp rest
    exact ⟨q,(synchronized_iff scene).mpr (Flow.VM.execution_iff.mpr
      (isolate_iff.mp body).1)⟩
  · rintro ⟨q,t,path⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp (classified false),Runs.bind_iff.mpr
      ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (checked_trace path),rfl⟩,.done⟩⟩

def Verified (file : File) :=
  Passed file ∧ ∀ enabled,
    let kinds := constructors enabled
    Trace (TypedArrayVisits.visit (trial file) kinds) () kinds () ∧
    ∀ le e, e ∈ kinds → Synchronized file le e

theorem verified (ok : TypedRABSetTarget.verify file = true) : Verified file := by
  have evidence := passed_iff.mpr (TypedRABSetTarget.sound ok)
  have ran := (Bool.and_eq_true_iff.mp ok).2
  have sync (le : Bool) (e : Element) : Synchronized file le e :=
    (checked_iff (p:=begin file.setup) (e:=e) (le:=le)
      (b:=extent e file.setup.initial zeros)
      (snapshot_iff.mpr (IteratorResizeEdit.transfer
        (IteratorStable.empty_image e le evidence.setup.size)))).mpr ran
  refine ⟨evidence,fun enabled => ⟨TypedArrayVisits.visit_iff.mpr ⟨rfl,?_⟩,fun le e _ => sync le e⟩⟩
  intro e hit
  have classified := (visits_iff.mp (evidence.loop false enabled).2 e hit).helper
  exact (trial_iff evidence.setup.size classified).mpr (sync false e)

def VerifiedPass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABSetTarget.readPiece true items source ∧
    TypedRABSetTarget.grouped items = some p ∧ Verified p

theorem verifiedBoth {src pre source : String} (cert : TypedRABSetTarget.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : VerifiedPass strict (script strict src) :=
  ⟨pre,source,cert.tree.items,cert.program,congrArg (script strict) bind,comment,
    cert.tree.source,cert.parse,verified cert.executed⟩

theorem accepted {strict : Bool} {effective : String} (ok : VerifiedPass strict effective) :
    Pass strict effective := by
  obtain ⟨pre,src,items,p,h,c,lex,read,full⟩ := ok
  exact ⟨pre,src,items,p,h,c,lex,read,full.1⟩

end JsProof.Test262.ResizeSetTarget
