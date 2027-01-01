import FlowTypedArrayDetachLookup
import Test262TypedArrayResize

/-!
For each attempt, convert the numeric size with ToIndex before
consulting the maximum and the independent resource bit. A failure
falls through to the call with the old extent and contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayResizeComposition
open Objects TypedArrays Flow.Linear TypedArrayFamily TypedArrayStates TypedArrayResize
open TypedArraySetup (Extent)
open DataViews (Bytes)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
variable {s : Setup} {k : Element} {item : Step} {resources le : Bool}
  {p : TypedArrayResize.Program} {fb : Calls Unit} {r : Schedule} {ev : Event}
  {h : History} {strict : Bool}


structure State where
  extent : Extent
  bytes : Bytes

def moved (a : State) (result : Bool × Extent) : State :=
  ⟨result.2,reallocate a.extent result a.bytes⟩

def request (k : Element) (req : Size) (resources : Bool) : Code State Bool :=
  .read fun a =>
    let result := match DataViews.toIndex (req.numeric k) with
      | .error _ => (false,a.extent)
      | .ok n => a.extent.resize n resources
    .write (moved a result) (.done result.1)

theorem request_eq {req : Size} (valid : req.valid = true) (k : Element)
    (resources : Bool) (a : State) :
    effect (request k req resources) a =
      let outcome := resize a.extent k req resources
      some (outcome.1,moved a outcome) := by
  rw [request,effect,exact_index valid]
  rfl

variable {a t : State} {req : Size}

theorem refused_iff (ok : req.valid = true) :
    Trace (request k req resources) a false t ↔
      (resize a.extent k req resources).1 = false ∧
        moved a (resize a.extent k req resources) = t := by
  rw [Trace,trace_iff,request_eq ok]
  dsimp only
  rw [Option.some.injEq,Prod.mk.injEq]

theorem refused_keeps (ok : req.valid = true)
    (run : Trace (request k req resources) a false t) :
    t.extent = a.extent ∧ ∀ id i, t.bytes id i = a.bytes id i := by
  obtain ⟨failure,rfl⟩ := (refused_iff ok).mp run
  exact failed_frame _ _ _ _ _ failure

theorem accepted (ok : req.valid = true)
    (run : Trace (request k req resources) a true t) :
    resources = true ∧ req.index k = .ok t.extent.bytes ∧ t.extent.bytes ≤ a.extent.limit ∧
    t.extent.limit = a.extent.limit ∧
    ∀ i, (i < min a.extent.bytes t.extent.bytes → t.bytes bufferId i = a.bytes bufferId i) ∧
      (a.extent.bytes ≤ i → i < t.extent.bytes → t.bytes bufferId i = 0) ∧
      (∀ j, j ≠ bufferId → t.bytes j i = a.bytes j i) := by
  rw [Trace,trace_iff,request_eq ok] at run
  dsimp only at run
  obtain ⟨yes,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  obtain ⟨enough,n,idx,limit,exactSize⟩ := permitted yes
  refine ⟨enough,?_,?_,?_,?_⟩
  · rw [moved,exactSize]; exact idx
  · rw [moved,exactSize]; exact limit
  · rw [moved,exactSize]
  · intro i
    have eq : resize a.extent k req resources =
        (true,(resize a.extent k req resources).2) := Prod.ext yes rfl
    rw [eq]
    exact retained _ _ _ _

end JsProof.Test262.TypedArrayResizeComposition
