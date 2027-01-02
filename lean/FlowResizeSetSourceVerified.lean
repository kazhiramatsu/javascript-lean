import FlowResizeSetSourceFile

/-! In addition to the equivalence at Pass, the staged source
certificate realizes one synchronized run for every matching pair.
Every split of this program has an exact shared intermediate state. -/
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
open TypedArrayFamily (visits_iff)

def Synchronized (p : File) (fixed le : Bool) (d e : Element) :=
  ∃ b, Start p fixed le d e b ∧
    (big e = big d → ∃ q m, Checked p.setup.views fixed e d le
      (begin p) (b,zeros) p.commands q m)

theorem ordinary (sync : Synchronized p fixed le d e) : Visit p fixed le d e := by
  obtain ⟨b,ready,body⟩ := sync
  refine ⟨b,ready,fun same => ?_⟩
  obtain ⟨_,_,path⟩ := body same
  exact checked_path path

def trial (p : File) (fixed derived : Bool) (d e : Element) :=
  setup p fixed derived d e
    ((isolate (begin p) (Flow.Series.compile (command p.setup.views e) p.commands)).bind
      fun _ => .done ())

theorem trial_runs (small : p.setup.initial ≤ 8) (sync : Synchronized p fixed le d e) :
    Runs machine (trial p fixed derived d e) () (decide (big d = big e)) () := by
  obtain ⟨b,ready,body⟩ := sync
  refine start_runs small ready ?_
  intro same
  obtain ⟨_,_,path⟩ := body same
  exact Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr
    ⟨Flow.VM.execution_iff.mp (checked_trace path),rfl⟩,.done⟩

def Verified (p : File) :=
  Passed p ∧ ∀ le enabled fixed derived,
    ResizePairs.Table (trial p fixed derived) (Synchronized p fixed le) (constructors enabled)

theorem verified (ok : TypedRABSetSource.verify p = true) : Verified p := by
  have evidence := passed_iff.mpr (TypedRABSetSource.sound ok)
  have ran := (Bool.and_eq_true_iff.mp ok).2
  refine ⟨evidence,?_⟩
  intro le enabled fixed derived
  have all := (evidence.loop le enabled fixed derived).2
  have sync := fun d (hd : d ∈ constructors enabled) e (he : e ∈ constructors enabled) =>
    show Synchronized p fixed le d e from by
      obtain ⟨b,ready,_⟩ := visits_iff.mp (visits_iff.mp all d hd) e he
      exact ⟨b,ready,fun same => (checked_iff ready.scene same).mpr ran⟩
  exact ⟨ResizePairs.matrix_iff.mpr fun d hd e he =>
    trial_runs evidence.setup.size (sync d hd e he),
    visits_iff.mpr fun d hd => visits_iff.mpr (sync d hd)⟩

def VerifiedPass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABSetSource.readPiece true items source ∧
    TypedRABSetSource.grouped items = some p ∧ Verified p

theorem verifiedBoth {src pre source : String} (cert : TypedRABSetSource.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : VerifiedPass strict (script strict src) :=
  ⟨pre,source,cert.tree.items,cert.program,congrArg (script strict) bind,comment,
    cert.tree.source,cert.parse,verified cert.executed⟩

theorem accepted {strict : Bool} {effective : String} (ok : VerifiedPass strict effective) :
    Pass strict effective := by
  obtain ⟨pre,src,items,p,h,c,lex,read,full⟩ := ok
  exact ⟨pre,src,items,p,h,c,lex,read,full.1⟩

end JsProof.Test262.ResizeSetSource
