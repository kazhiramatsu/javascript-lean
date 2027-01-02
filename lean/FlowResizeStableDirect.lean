import FlowResizeStableGate
import FlowTypedRABSequenceBatch

/-! Execute the direct helper in the current view. A failed call
exits at validation. A normal call compiles the traversal using the
actual current length, including a zero-length live view. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeStable
open IteratorStable (Handler Query Expected Context converted increment collected resultId)
open IteratorResizeCallback (State Memory initial callbackId concrete)
open IteratorRegrow (Views)
open IteratorResize (Buffer Image Region)
open Flow.Linear (Code machine effect fetch require require_iff insist test isolate)
open Flow (Runs)
open Objects.ArrayCallback (Method Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Iteration
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {q : Query} {m : Method} {fn : Handler} {c : Context} {vs : Views}
  {s : Buffer} {e : Element} {le big : Bool} {b : Block}
  {i n : Nat} {v : V} {h t : Memory} {out : Trail IteratorResizeCallback.State}
open Flow.Callback
open Objects.TypedArrays (Witness)
open TypedRABStable (supported)
variable {a : TypedRABStable.Query}
open TypedArrayFactoryComposition (required)

def dispatch (vs : Views) (s : Buffer) (e : Element) (a : TypedRABStable.Query) :
    Code Unit Unit :=
  match (a.view vs).length s.size with
  | none => require (a.raises = true) (.done ())
  | some n => require (a.raises = false) <| compare (typed a vs s (format e).big n) a.call

theorem dispatches (ran : Branch a vs s e le b) : Trace (dispatch vs s e a) () () () := by
  rcases ran with ⟨yes,outside,_⟩|⟨no,n,out,live,_,checked,_⟩
  · have absent : (a.view vs).length s.size = none := by
      rw [IteratorResize.Region.length,ite_eq_right (Nat.not_le_of_gt outside)]
    rw [dispatch,absent]
    exact required.mpr ⟨yes,Flow.VM.execution_iff.mpr .done⟩
  · rw [dispatch,live]
    exact required.mpr ⟨no,compare_iff.mpr ⟨out,checked⟩⟩

def direct (c : Context) (e : Element) (s : Buffer) (a : TypedRABStable.Query) : Code Unit Unit :=
  require (a.call.fn ∈ c.functions) <| require (a.call.isArray = c.array) <|
    require (supported a.call.method = true) <| dispatch c.views s e a

def directLens (c : Context) : ResizeSequence.Lens (TypedRABStable.engine c) where
  code := direct c
  inspect := Direct c
  realizes := direct_iff
  runs := by
    rintro _ _ _ _ _ _ ⟨_,fn,mode,ok,_,ran⟩
    rw [direct,required,required,required]
    exact ⟨fn,mode,ok,dispatches ran⟩

end JsProof.Test262.ResizeStable
