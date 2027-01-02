import FlowTypedLocaleCaptureBox

/-! Save the receivers into a newly constructed ordinary array.
Read length after each push and inspect the final two own entries. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleCaptureComposition
open TypedLocaleCapture
open Objects (Heap Object)
open Objects.TypedArrays (Element)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory)
open Flow.Linear (Code machine effect)
open Flow.Effect (Implements)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {p : TypedLocaleCapture.Program} {e : Element} {f : Factory} {a b : Snapshot}
  {x y : V} {strict : Bool} {h t : Memory}
open Objects.Assign (lengthKey indexKey)
open Objects.Arrays (literal writeElement lengthDesc)
open Flow.Linear (fetch fetch_done)
open TypedCtorNewComposition (expect expect_iff)
open Flow.CallbackReceiver (trace_iff)

def push (i : Nat) (x : V) : Code Object Unit := .read fun o =>
  let r := writeElement o i true (indexKey i) x
  if r.1 then .write r.2 (.done ()) else .blocked "receiver push failed"

theorem push_iff {s u : Object} {i : Nat} :
    Trace (push i x) s () u ↔ writeElement s i true (indexKey i) x = (true,u) := by
  rw [Trace,Flow.VM.execution_iff,push,Flow.Runs.read_iff]
  dsimp only
  cases writeElement s i true (indexKey i) x with
  | mk ok after =>
    cases ok with
    | false => constructor <;> intro bad <;> cases bad
    | true =>
      constructor
      · intro ran; cases ran with
        | write tail => cases tail; rfl
      · rintro eq; cases eq; exact .write .done

def Stored (x y : V) :=
  Trace (fetch (literal (some 0) []) .done) () empty () ∧
    Trace (push 0 x) empty () (first x) ∧
    Trace (expect ((first x).own lengthKey = some (lengthDesc 1 true))) () () () ∧
    Trace (push 1 y) (first x) () (second x y) ∧
    Trace (expect ((second x y).own lengthKey = some (lengthDesc 2 true))) () () () ∧
    Trace (expect ((second x y).own (indexKey 0) = some (.fresh x))) () () () ∧
    Trace (expect ((second x y).own (indexKey 1) = some (.fresh y))) () () ()

theorem stored_iff : Stored x y ↔ Pushed x y := by
  rw [Stored,push_iff,expect_iff,push_iff,expect_iff,expect_iff,expect_iff,
    Trace,Flow.VM.execution_iff,fetch_done]
  exact ⟨fun ⟨⟨made,_⟩,one,n,two,m,a,b⟩ => ⟨made,one,n,two,m,a,b⟩,
    fun ok => ⟨⟨ok.created,rfl⟩,ok.one,ok.afterOne,ok.two,ok.afterTwo,ok.atZero,ok.atOne⟩⟩

theorem pair_iff :
    (Captured strict x y ∧ Stored (kept strict 0 x) (kept strict 1 y)) ↔ Pair strict x y := by
  rw [stored_iff]
  constructor
  · rintro ⟨⟨a,b,one,two,u,v⟩,pushed⟩
    exact ⟨⟨a,b,trace_iff.mp one,trace_iff.mp two,cast_iff.mp u,cast_iff.mp v⟩,pushed⟩
  · intro ok
    obtain ⟨a,b,one,two,u,v⟩ := ok.bound
    exact ⟨⟨a,b,trace_iff.mpr one,trace_iff.mpr two,cast_iff.mpr u,cast_iff.mpr v⟩,ok.pushes⟩

end JsProof.Test262.TypedLocaleCaptureComposition
