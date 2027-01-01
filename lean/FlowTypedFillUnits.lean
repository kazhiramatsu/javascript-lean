import FlowTypedFillBytes

/-!
At each index, encode the initializer in the concrete element kind.
Only exact round trips enter this path. A successful step writes the
word with the chosen byte order before advancing the byte offset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedFill
open Objects TypedArrays DataViews Flow.Linear
open TypedArrayIndex (Snapshot Filled region converted)
open TypedArrayResize (format)
open DataViewFlow (Trace)
open ByteConversions (Column)
variable {s t u v : Bytes} {w : Witness} {le : Bool} {i : Nat} {col : Column}


def cell (w : Witness) (le : Bool) (i : Nat) (x : Values.Datum) : Code Bytes Unit :=
  let fmt := format w.view.element
  fetch (fmt.encode (converted w.view.element x)) fun encoded =>
    Flow.Linear.require (fmt.decode encoded.1 = .primitive x) <|
      .read fun s => .write ((region w le i).write encoded.1 s) (.done ())

theorem cell_iff {x : Values.Datum} :
    Trace (cell w le i x) s () t ↔
      ∃ word nan, (format w.view.element).encode (converted w.view.element x) = some (word,nan) ∧
        (format w.view.element).decode word = .primitive x ∧
        (region w le i).write word s = t := by
  rw [Trace,Flow.VM.execution_iff,cell]
  dsimp only
  cases (format w.view.element).encode (converted w.view.element x) with
  | none =>
    constructor
    · intro blocked; cases blocked
    · rintro ⟨_,_,bad,_⟩; cases bad
  | some pair =>
    obtain ⟨n,nan⟩ := pair
    rw [fetch,require_iff,Flow.Runs.read_iff,Flow.Runs.write_iff,
      Flow.Runs.done_iff,and_iff_right rfl]
    constructor
    · rintro ⟨ok,same⟩; exact ⟨n,nan,rfl,ok,same⟩
    · rintro ⟨_,_,eq,ok,same⟩; cases eq; exact ⟨ok,same⟩

def fill (w : Witness) (le : Bool) (i : Nat) : Column → Code Bytes Unit
  | [] => .done ()
  | x::xs => (cell w le i x).bind fun _ => fill w le (i+1) xs

theorem cons {x : Values.Datum} :
    Trace (fill w le i (x::col)) s () t ↔
      ∃ mid, Trace (cell w le i x) s () mid ∧ Trace (fill w le (i+1) col) mid () t := by
  rw [Trace,fill,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩
    exact ⟨_,Flow.VM.execution_iff.mpr first,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨_,first,last⟩
    exact ⟨(),_,Flow.VM.execution_iff.mp first,Flow.VM.execution_iff.mp last⟩

theorem filled (ran : Trace (fill w le i col) s () t) : Filled w le i col s t := by
  induction col generalizing i s with
  | nil => cases Flow.VM.execution_iff.mp ran; exact .nil
  | cons x xs ih =>
    obtain ⟨_,first,rest⟩ := cons.mp ran
    obtain ⟨_,_,encoded,decoded,rfl⟩ := cell_iff.mp first
    exact .cons encoded decoded ((region w le i).stores _ s) (ih rest)

theorem transport (evidence : Filled w le i col t u) (eq : Same s t) :
    ∃ v, Trace (fill w le i col) s () v ∧ Same v u := by
  induction evidence generalizing s with
  | nil => exact ⟨s,Flow.VM.execution_iff.mpr .done,eq⟩
  | cons encoded decoded write _ ih =>
    obtain ⟨v,tail,same⟩ := ih (same_write eq write)
    exact ⟨v,cons.mpr ⟨_,cell_iff.mpr ⟨_,_,encoded,decoded,rfl⟩,tail⟩,same⟩

theorem canonical (evidence : Filled w le i col s t) :
    ∃ v, Trace (fill w le i col) s () v ∧ Same v t :=
  transport evidence (identical s)

end JsProof.Test262.TypedFill
