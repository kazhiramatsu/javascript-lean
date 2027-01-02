import FlowDataViewEvents
import Test262TypedNaNOriginPolicy

/-! A paired trace contains one index, encoded word and variability
flag per source write. Different indices can select different words.
Histories are stored newest first, so the tail executes first. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNOrigin (Paired Choice pick)
open TypedColumn (update)
open Flow (Runs)
abbrev Lane := Nat × Nat × Bool
abbrev Stores := History × History
variable {l r : History} {rows : List Lane} {word : Nat} {varies : Bool}

def record (a b : Witness) (le : Bool) : List Lane → Code Stores Unit
  | [] => .done ()
  | (i,word,varies)::xs => (record a b le xs).bind fun _ =>
    .read fun h => .write
      (update a le i word varies::h.1,update b le i word varies::h.2) (.done ())

def Sync (a b : Witness) (le : Bool) (l r : History) :=
  ∃ rows, Trace (record a b le rows) ([],[]) () (l,r)

theorem sync_iff : Sync a b le l r ↔ Paired a b le l r := by
  constructor
  · rintro ⟨rows,tr⟩
    rw [Trace,Flow.VM.execution_iff] at tr
    induction rows generalizing l r with
    | nil => cases tr;exact .empty
    | cons lane rows ih =>
      obtain ⟨i,word,varies⟩ := lane
      rw [record,Runs.bind_iff] at tr
      obtain ⟨⟨⟩,⟨u,v⟩,earlier,next⟩ := tr
      have eq := (Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp next))).2
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .more (ih earlier)
  · intro pair
    induction pair with
    | empty => exact ⟨[],Flow.VM.execution_iff.mpr .done⟩
    | @more l r i word flag _ ih =>
      obtain ⟨rows,run⟩ := ih
      exact ⟨(i,word,flag)::rows,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
        ⟨(),(l,r),Flow.VM.execution_iff.mp run,.read (.write .done)⟩)⟩

theorem replay_at (sync : Sync a b le l r)
    (kind : a.view.element = b.view.element) (offset : a.view.offset = b.view.offset)
    (choose : Choice) (allowed : Admits (pick choose) l) :
    Admits (pick choose) r ∧ ∀ j,
      replay (pick choose) l a.view.buffer j = replay (pick choose) r b.view.buffer j := by
  have pair := sync_iff.mp sync
  exact ⟨pair.allowed kind offset choose allowed,pair.bytes kind offset choose⟩

end JsProof.Test262.NaNFlow
