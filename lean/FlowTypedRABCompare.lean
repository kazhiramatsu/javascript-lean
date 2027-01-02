import FlowTypedRABCell
import Test262IteratorResizeEditCompare
import FlowLinearFetch

/-! Observe the result through the current witness, preserving the
read-only block across every successful normalization. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAccess
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open IteratorResizeEdit (Memory memory fromValue base)
open ForOf.Resize (scalar conversion load)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V}

open IteratorResizeEdit (Compared Equal)
open DataViewFlow (Trace)
variable {xs : List Datum}

def column (r : Region) (e : Element) (le : Bool) (i : Nat) : List Datum → Code Block Unit
  | [] => .done ()
  | x::xs => (read r e le i).bind fun v =>
      fetch (normalize v) fun d => require (d = x) (column r e le (i+1) xs)

theorem column_iff : Runs machine (column r e le i xs) b () d ↔ Compared r e le b i xs ∧ b = d := by
  induction xs generalizing i with
  | nil =>
    rw [column,Runs.done_iff]
    exact and_congr ⟨fun _ => .done,fun _ => rfl⟩ Iff.rfl
  | cons x xs ih =>
    rw [column,Runs.bind_iff]
    constructor
    · rintro ⟨v,u,ran,more⟩
      obtain ⟨seen,rfl⟩ := read_iff.mp (Flow.VM.execution_iff.mpr ran)
      obtain ⟨got,normalized,rest⟩ := Flow.Linear.fetch_runs.mp more
      obtain ⟨rfl,next⟩ := Flow.Linear.require_iff.mp rest
      exact ⟨.step seen normalized (ih.mp next).1,(ih.mp next).2⟩
    · rintro ⟨checked,same⟩
      cases checked with
      | step first normalized rest =>
        exact ⟨_,b,Flow.VM.execution_iff.mp (read_iff.mpr ⟨first,rfl⟩),
          Flow.Linear.fetch_runs.mpr ⟨_,normalized,Flow.Linear.require_iff.mpr
            ⟨rfl,ih.mpr ⟨rest,same⟩⟩⟩⟩

def compare (r : Region) (e : Element) (le : Bool) (xs : List Datum) : Code Block Unit :=
  .read fun b => require ((r.record e b).length.getD 0 = xs.length) (column r e le 0 xs)

theorem compare_iff :
    Trace (compare r e le xs) b () d ↔ Equal r e le b xs ∧ b = d := by
  rw [Trace,Flow.VM.execution_iff,compare,Runs.read_iff,Flow.Linear.require_iff,column_iff,Equal,and_assoc]

end JsProof.Test262.ResizeAccess
