import FlowTypedTransformCall

/-! Map calls a closure and commits one encoded lane before touching
the next element. The output history is threaded through each step. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransformComposition
open TypedTransform
open GeneratorMeta (V flag)
open Values (Datum)
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes History)
open ByteConversions (Column)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {q : Trial} {b : TypedTransform.Body} {xs ys : Column}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {a : Snapshot} {x y : Datum} {v : V} {i : Nat} {s t : Objects.DataViews.History} {w : Witness}
  {mapped : Bool} {area : Area} {p : TypedTransform.Program}
open TypedColumnPlans (writes writes_iff)
open TypedSetStoreComposition (assertResult assert_iff)

def write (w : Witness) (le : Bool) (i : Nat) : V → Code Objects.DataViews.History Datum
  | .primitive d => (assertResult (writes w le i [d]) [d]).bind fun _ => .done d
  | _ => .blocked "nonprimitive map result"

theorem write_iff : Trace (write w le i v) s y t ↔
    v = .primitive y ∧ TypedColumn.Writes w le i [y] [y] s t := by
  cases v with
  | primitive d =>
    rw [write,Trace,Flow.VM.execution_iff,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,post,ran,done⟩
      cases done
      exact ⟨rfl,writes_iff.mp (assert_iff.mp (Flow.VM.execution_iff.mpr ran))⟩
    · rintro ⟨eq,run⟩
      cases eq
      exact ⟨(),t,Flow.VM.execution_iff.mp (assert_iff.mpr (writes_iff.mpr run)),.done⟩
  | _ => exact ⟨fun h => (by cases Flow.VM.execution_iff.mp h),fun bad => (by cases bad.1)⟩

def map (a : Snapshot) (b : TypedTransform.Body) (w : Witness) :
    Nat → Column → Code Objects.DataViews.History Column
  | _,[] => .done []
  | i,x::xs =>
    ask (call a true b i x) fun v =>
      (write w a.little i v).bind fun y =>
        (map a b w (i+1) xs).bind fun ys => .done (y::ys)

theorem map_iff : Trace (map a b w i xs) s ys t ↔ Mapped a b w i xs ys s t := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · induction xs generalizing i s ys with
    | nil =>
      intro done; cases done; exact .done
    | cons x xs ih =>
      intro ran
      rw [map,ask_iff] at ran
      obtain ⟨v,call,more⟩ := ran
      obtain ⟨y,post,commit,next⟩ := Runs.bind_iff.mp more
      obtain ⟨rfl,stored⟩ := write_iff.mp (Flow.VM.execution_iff.mpr commit)
      obtain ⟨tail,stop,later,finish⟩ := Runs.bind_iff.mp next
      cases finish
      exact .next (call_iff.mp call) stored (ih later)
  · intro path
    induction path with
    | done => exact .done
    | next applied stored _ ih =>
      rw [map,ask_iff]
      exact ⟨_,call_iff.mpr applied,Runs.bind_iff.mpr
        ⟨_,_,Flow.VM.execution_iff.mp (write_iff.mpr ⟨rfl,stored⟩),
          Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩⟩

end JsProof.Test262.TypedTransformComposition
