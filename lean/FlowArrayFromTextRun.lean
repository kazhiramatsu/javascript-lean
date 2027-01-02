import FlowArrayFromText

/-! On strings the abstract call has already consumed the GetMethod and
iterator opening stages. Reuse the same driver at the capture frame. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FromPlan
open Linear (Code effect machine sequence)
open Objects (Heap ObjectId)
open Objects.Iteration
open Objects.Iteration.ArrayFrom (Context Ops Operation Action Frame End Phase)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {ctx : Context}
  {p q : Frame} {out : End S} {fuel : Nat}

open Objects.Iteration.ArrayFrom.TextSource (input Entry Opened)
open Test262.TypedIntrinsic (dispatch dispatches)
open Values (Text)
variable {realm : Objects.Boxing.Realm S} {port : Port S} {ctor : Objects.Value}
  {symbol : Objects.SymbolId} {x : Text} {i j : ObjectId}

def text (port : Port S) (ops : Ops S) (realm : Objects.Boxing.Realm S)
    (ctor : Objects.Value) (symbol : Objects.SymbolId) (fuel : Nat) (h : Heap S) (x : Text) :
    Code Unit (End S) :=
  (Linear.isolate h ((openText port ops realm ctor symbol x).bind fun pair =>
    drive port (ArrayFrom.TextSource.context ctor symbol x) ops fuel
      (.capture pair.1 pair.2))).bind fun result => .done ⟨result.1.1,result.1.2,result.2⟩

theorem text_iff (ok : Models port ops) :
    Runs machine (text port ops realm ctor symbol fuel h x) () out () ↔
      ArrayFrom.TextSource.run ops (boxing realm) ctor symbol fuel h x = some out := by
  rw [text,Runs.bind_iff,ArrayFrom.TextSource.run]
  constructor
  · rintro ⟨⟨⟨site,status⟩,t⟩,⟨⟩,did,done⟩
    cases done
    obtain ⟨⟨a,it⟩,u,opened,rest⟩ := Runs.bind_iff.mp (Linear.isolate_iff.mp did).1
    rw [ArrayFrom.TextSource.open_iff.mpr ((open_text_iff ok).mp opened)]
    exact (bounded_iff (out:=⟨site,status,t⟩) ok).mp (VM.execution_iff.mpr rest)
  · intro run
    obtain ⟨⟨a,it,u⟩,got,ran⟩ := Objects.Assign.bind_some_iff.mp run
    refine ⟨((out.phase,out.status),out.heap),(),Linear.isolate_iff.mpr ⟨Runs.bind_iff.mpr ⟨(a,it),u,
      (open_text_iff ok).mpr (ArrayFrom.TextSource.open_iff.mp got),?_⟩,rfl⟩,.done⟩
    exact VM.execution_iff.mp ((bounded_iff ok).mpr ran)

end JsProof.Flow.FromPlan
