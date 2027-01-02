import FlowTypedCallbackInit
import ObjectTypedArrayElement

/-! Encode and assign a fixed-width element. Observe both the bytes
obtained from the concrete write and each representation allowed by
the abstract codec. Equality of byte images is pointwise. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedStorage
open Objects.TypedArrays (Fixed SetRead)
open Objects.DataViews (Bytes Format Admits Update)
open Flow.Linear (Code require fetch)
open TypedFill (Same)
open DataViewFlow (Trace)
variable {a : Fixed} {f : Format} {le : Bool} {i word : Nat} {x y : Objects.Value} {nan : Bool}
  {h t u : Bytes}

def write (a : Fixed) (f : Format) (le : Bool) (i : Nat) (x : Objects.Value) : Code Bytes (Nat × Bool) :=
  require (f.width = a.kind.bytes) <| require (i < a.count) <|
    fetch (f.encode x) fun encoded => .read fun h =>
      .write ((a.span le i).write encoded.1 h) (.done encoded)

theorem write_iff : Trace (write a f le i x) h (word,nan) t ↔
    f.width = a.kind.bytes ∧ i < a.count ∧ f.encode x = some (word,nan) ∧
      (a.span le i).write word h = t := by
  rw [write,Trace,Flow.VM.execution_iff,Flow.Linear.require_iff,Flow.Linear.require_iff]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  cases f.encode x with
  | none =>
    constructor
    · intro no; cases no
    · rintro ⟨no,_⟩; cases no
  | some pair =>
    rw [fetch,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff,Option.some.injEq]
    constructor <;> rintro ⟨eq,out⟩ <;> cases eq <;> exact ⟨rfl,out⟩

def verifyCell (a : Fixed) (f : Format) (le : Bool) (i : Nat) (y : Objects.Value) : Code Bytes Unit :=
  .read fun h => require (a.get f le i h = y) (.done ())

theorem verified : Trace (verifyCell a f le i y) t () t ↔ a.get f le i t = y := by
  rw [verifyCell,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,Flow.Linear.require_iff]
  exact ⟨And.left,fun h => ⟨h,.done⟩⟩

def Cell (a : Fixed) (f : Format) (le : Bool) (i : Nat) (x y : Objects.Value) (h t : Bytes) :=
  ∃ word nan u, Trace (write a f le i x) h (word,nan) u ∧ Same u t ∧
    Trace (verifyCell a f le i y) t () t ∧
    ∀ pick, Admits pick [⟨a.span le i,f,word,nan⟩] →
      let after := (a.span le i).write (pick ⟨a.span le i,f,word,nan⟩) h
      Trace (verifyCell a f le i y) after () after

theorem cell_iff : Cell a f le i x y h t ↔ SetRead a f le i x y h t := by
  constructor
  · rintro ⟨word,nan,u,run,same,check,all⟩
    obtain ⟨width,index,encoded,rfl⟩ := write_iff.mp run
    exact ⟨width,index,⟨word,nan,encoded,
      TypedFill.stored_image ((a.span le i).stores word h) same,
      fun pick ok => verified.mp (all pick ok)⟩,verified.mp check⟩
  · intro ok
    obtain ⟨word,nan,enc,mem,all⟩ := ok.effect
    exact ⟨word,nan,_,write_iff.mpr ⟨ok.width,ok.index,enc,rfl⟩,
      ((a.span le i).stores word h).unique mem,verified.mpr ok.observed,
      fun pick allowed => verified.mpr (all pick allowed)⟩

end JsProof.Test262.TypedStorage
