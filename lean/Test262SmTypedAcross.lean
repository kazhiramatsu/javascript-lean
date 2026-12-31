import Test262SmTypedAcrossRun

/-!
The actual inner iteration carries the same donor through all twenty pairs. Each step retains its donor bytes and both result views through the final assertion. Each byte order and every legal initial history has such a run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAcross
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open SmTypedClone (Each Holds record)
open SmTypedLoop (Visits)
open SmTypedShell (Loop)

def Visit (p : Program) (a : Ctor) (le : Bool) (b : Ctor) (h t : Bytes) :=
  Matched p a b ∧ ∃ temp built, Pair a b p.input le h temp built t

def Swept (p : Program) (a : Ctor) (le : Bool) (h : Bytes) :=
  ∃ t, Loop .any (Visit p a le) h t ∧ Holds (source a p.input) le t 0 p.input ∧
    ∀ i, t (source a p.input).view.buffer i = h (source a p.input).view.buffer i

theorem sweep {p a le h} (ok : Checked p) (member : a ∈ roster .any)
    (cells : Holds (source a p.input) le h 0 p.input) : Swept p a le h := by
  have execute : ∀ cs : List Ctor, (∀ c ∈ cs, c ∈ roster .any) →
      ∀ s, Holds (source a p.input) le s 0 p.input → ∃ t,
        Visits (Visit p a le) cs s t ∧
          ∀ i, t (source a p.input).view.buffer i = s (source a p.input).view.buffer i := by
    intro cs
    induction cs with
    | nil => exact fun _ s _ => ⟨s,.done,fun _ => rfl⟩
    | cons c cs ih =>
      intro valid s data
      have matchOne := matched ok member (valid c (.head _))
      obtain ⟨tmp,mid,u,one⟩ := matchOne.actual le s data
      obtain ⟨t,rest,kept⟩ :=
        ih (fun d hd => valid d (.tail _ hd)) u (SmTypedClone.kept data one.preserved)
      exact ⟨t,.more ⟨matchOne,tmp,mid,one⟩ rest,fun i => (kept i).trans (one.preserved i)⟩
  obtain ⟨t,steps,kept⟩ := execute _ (fun _ h => h) h cells
  exact ⟨t,SmTypedShell.loop_iff.mpr steps,SmTypedClone.kept cells kept,kept⟩

def Row (p : Program) (a : Ctor) :=
  Donor p a ∧ ∀ le, ∃ log,
    TypedColumn.Built false p.input p.input a.element .passthrough le log ∧
    DataViews.Admits DataViews.Update.word log ∧ ∀ pick, DataViews.Admits pick log →
      ∃ t, Result (record a.element p.input) (source a p.input) a.shared p.input le
        (DataViews.replay pick log) t ∧ Swept p a le t

theorem row {p a} (ok : Checked p) (member : a ∈ roster .any) : Row p a := by
  have produced := donor ok member
  refine ⟨produced,?_⟩
  intro le
  obtain ⟨log,body,baseChoice,any⟩ := produced.memory le
  refine ⟨log,body,baseChoice,?_⟩
  intro pick admissible
  obtain ⟨t,made⟩ := any pick admissible
  exact ⟨t,made,sweep ok member made.contents.1⟩

structure Runs (p : Program) : Prop where
  checked : Checked p
  executed : Each .any (Row p)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro passed
    have ok := checked_iff.mp passed
    exact ⟨ok,SmTypedClone.each_iff.mpr (fun _ member => row ok member)⟩
  · intro done
    exact checked_iff.mpr done.checked

theorem Runs.concrete {p a b} (ok : Runs p)
    (source : a ∈ roster .any) (destination : b ∈ roster .any) : Matched p a b :=
  matched ok.checked source destination

theorem counts :
    let n := (roster .any).length
    let shared := ((roster .any).filter Ctor.shared).length
    n*n = 400 ∧ 2*n*n = 800 ∧ shared+n*shared = 210 :=
  ⟨rfl,rfl,rfl⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict : Bool} {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedAcross
