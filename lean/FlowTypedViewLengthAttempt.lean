import FlowTypedViewLengthRead

/-! Attempt a conversion and then a resize. A failed allocation and a
successful resize each consume one bit, even when the size is unchanged.
Preserve the incoming assertion variable when the chosen arm omits it. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLengthComposition
open TypedViewLength
open TypedArrayStates (Layout targetId bufferId)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block resized Resize)
open TypedArrayResize (Size)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {p : TypedViewLength.Program} {l : Layout} {b t : Block}
  {x v : Option Nat} {ss tail : List Step} {bits rest : List Bool} {allow tight : Bool}
  {call : Objects.Calls Unit} {f : Field} {a y z : Option TypedViewLength.Formula} {req : Size} {n : Nat}
open TypedResizeComposition (adjust adjust_iff)
open Objects.DataViews (toIndex)
open Flow.Linear (fetch fetch_runs)

def amount (req : Size) (l : Layout) :=
  match toIndex (req.numeric l.kind) with
  | .error _ => none
  | .ok n => some n

theorem amount_iff : amount req l = some n ↔ toIndex (req.numeric l.kind) = .ok n := by
  rw [amount]
  cases toIndex (req.numeric l.kind) with
  | error => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | ok => rw [Option.some.injEq,Except.ok.injEq]

def revise (l : Layout) (tight : Bool) (req : Size)
    (y z : Option TypedViewLength.Formula) (allow : Bool) (rest : List Bool) : Code State Unit :=
  .read fun w =>
    fetch (amount req l) fun n =>
      require (tight = true → req.valid = true ∧ n ≤ w.1.maximum)
        ((isolate w.1 (assertResult (adjust bufferId n allow) allow)).bind fun result =>
          .write (result.2,assign l w.2.1 (if allow then y else z),rest) (.done ()))

def attempt (l : Layout) (tight : Bool) (req : Size)
    (y z : Option TypedViewLength.Formula) : Code State Unit :=
  .read fun w => match w.2.2 with
    | [] => .blocked "missing resize decision"
    | bit::rest => revise l tight req y z bit rest

theorem attempt_iff {u : State} :
    Trace (attempt l tight req y z) (b,x,allow::rest) () u ↔
      ∃ n t, toIndex (req.numeric l.kind) = .ok n ∧
        (tight = true → req.valid = true ∧ n ≤ b.maximum) ∧
        Resize bufferId b n allow (allow,t) ∧ (t,assign l x (if allow then y else z),rest) = u := by
  rw [Trace,Flow.VM.execution_iff,attempt,Runs.read_iff]
  change Runs machine (revise l tight req y z allow rest) (b,x,allow::rest) () u ↔ _
  rw [revise,Runs.read_iff,fetch_runs]
  constructor
  · rintro ⟨n,idx,ran⟩
    obtain ⟨allowed,step⟩ := require_iff.mp ran
    obtain ⟨⟨⟨⟩,t⟩,_,read,write⟩ := Runs.bind_iff.mp step
    obtain ⟨act,rfl⟩ := isolate_iff.mp read
    exact ⟨n,t,amount_iff.mp idx,allowed,adjust_iff.mp
      (assert_iff.mp (Flow.VM.execution_iff.mpr act)),
      (Runs.done_iff.mp (Runs.write_iff.mp write)).2⟩
  · rintro ⟨n,t,idx,allowed,changed,rfl⟩
    exact ⟨n,amount_iff.mpr idx,require_iff.mpr ⟨allowed,Runs.bind_iff.mpr ⟨((),t),_,
      isolate_iff.mpr ⟨Flow.VM.execution_iff.mp
        (assert_iff.mpr (adjust_iff.mpr changed)),rfl⟩,.write .done⟩⟩⟩

theorem exhausted {u : State} :
    ¬ Trace (attempt l tight req y z) (b,x,[]) () u := by
  intro ran
  cases Runs.read_iff.mp (Flow.VM.execution_iff.mp ran)

end JsProof.Test262.TypedViewLengthComposition
