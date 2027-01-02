import FlowResizeBatchChoose
import FlowTypedRABGate
import FlowResizeFillCast
import FlowTypedRangeLookup

/-! Resolve the inherited method and evaluate the fill argument even
when receiver validation will throw. Test both possible prototype
shapes used by the constructor helper. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open TypedRABBatch (property entry)
open TypedArrayBrands (resolve)
open IteratorResizeCallback (shape)
open GeneratorMeta (num)

def Selected (e : Element) (j : Job) :=
  resolve .prototype (property j) = some (entry j) ∧ (entry j).route = .validate ∧
  ResizeAccess.Method e (property j) (entry j).id

theorem selected_iff : Selected e j ↔ TypedRABBatch.Selected e j :=
  and_congr Iff.rfl (and_congr Iff.rfl ResizeAccess.method_iff)

def bigint (n : Nat) : Code Unit BigIntConversion.Result :=
  Flow.Linear.fetch (BigIntConversion.invoke (num n)) .done

theorem bigint_iff :
    Trace (bigint n) () (.value n) () ↔ BigIntConversion.Called (num n) (.value n) := by
  rw [bigint,Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read,BigIntConversion.called_iff]

def Argument (e : Element) : Job → Prop
  | .fill n _ =>
    (∀ derived, Trace (ResizeFill.branch (shape e derived)) () (format e).big ()) ∧
    ((format e).big = true → Trace (bigint n) () (.value n) ())
  | _ => True

theorem argument_iff : Argument e j ↔ TypedRABBatch.Argument e j := by
  cases j with
  | fill =>
    exact and_congr (forall_congr' fun _ => ResizeFill.branch_iff)
      (imp_congr_right fun _ => bigint_iff)
  | _ => exact Iff.rfl

def argument (e : Element) (derived : Bool) : Job → Code Unit Unit
  | .fill n _ =>
    (ResizeFill.branch (shape e derived)).bind fun big =>
      require (big = (format e).big) <|
        if big then (bigint n).bind fun out => require (out = .value n) (.done ())
        else .done ()
  | _ => .done ()

theorem evaluated (derived : Bool) (ok : Argument e j) :
    Runs machine (argument e derived j) () () () := by
  cases j with
  | fill =>
    refine Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp (ok.1 derived),require_iff.mpr ⟨rfl,?_⟩⟩
    by_cases big : (format e).big = true
    · rw [ite_eq_left big]
      exact Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp (ok.2 big),require_iff.mpr ⟨rfl,.done⟩⟩
    · rw [ite_eq_right big]
      exact .done
  | _ => exact .done

end JsProof.Test262.ResizeBatch
