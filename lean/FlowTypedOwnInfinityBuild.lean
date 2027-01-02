import FlowTypedOwnInfinityDetached
import FlowTypedInputCellsImage

/-! The constructor consumes one iterator value and reaches valueOf
after the done check. Retain the concrete heap and phase, event order,
raw cell and all admissible byte representations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinityComposition
open TypedOwnInfinity
open Objects (Heap)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros)
open TypedInputCells (State)
open GeneratorMeta (V key num)
open Flow.Linear (Code)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff executeAt executeAt_iff)
open TypedArrayFactoryComposition (followed)
variable {p : TypedOwnInfinity.Program} {e : Element} {v : Nat}
open Objects.TypedArrays.Static (End)
open TypedInputCells (ops)
open TypedInputCellsComposition (Image image_iff port models)
open TypedInput (request)
open TypedStaticGate.Id (arrayProto)
open TypedInputHooks (sample literal)
variable {out : End State} {big : Bool}

def Build (big : Bool) (e : Element) (out : End State) :=
  Flow.TypedSequence.Constructed (port big (call big)) (ops big (call big)) e request initial out

theorem unique {other : End State} (a : Build big e out) (b : Build big e other) : out = other :=
  Flow.TypedSequence.Constructed.unique (models _ _) a b

def Built (big : Bool) (e : Element) (out : End State) :=
  Objects.Arrays.literal (some arrayProto) [some sample] = some input ∧
  count initial.extra = 0 ∧ Build big e out ∧ Healthy big out ∧
  Image location e out.heap.extra.raw [literal big 9] ∧ count out.heap.extra = 1

theorem built_iff : Built big e out ↔ TypedOwnInfinity.Constructed big e out := by
  rw [Built,Build,Flow.TypedSequence.construct_iff (models _ _),image_iff]
  constructor
  · rintro ⟨a,b,c,d,f,g⟩
    exact ⟨a,b,c,fun _ other => other.unique c,d,f,g⟩
  · intro ok
    exact ⟨ok.array,ok.first,ok.action,ok.healthy,ok.image,ok.last⟩

theorem order (ok : Built big e out) :
    out.heap.extra.log = expected ∧ count out.heap.extra = 1 :=
  ⟨ok.2.2.2.1.2.2.2.2.2,ok.2.2.2.2.2⟩

end JsProof.Test262.TypedOwnInfinityComposition
