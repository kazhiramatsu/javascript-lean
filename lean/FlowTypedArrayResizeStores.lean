import FlowTypedArrayResizeRequest

/-!
The original method fragment specifies stores of zero on a zero
block. Encode and execute each store separately. The exact replay
formula is algebraic for arbitrary bytes. Its interpretation as the
method's writes requires the ZeroBlock hypothesis.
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
variable {a t : State}


def writeAt (s : Setup) (k : Element) (le : Bool) (i : Nat) : Code State Unit :=
  fetch ((format k).encode (zeroValue k)) fun encoded =>
    .read fun a => .write ⟨a.extent,(span s k le i).write encoded.1 a.bytes⟩ (.done ())

def writes (s : Setup) (k : Element) (le : Bool) := Flow.Series.compile (writeAt s k le)

theorem write_eq (s : Setup) (k : Element) (le : Bool) (i : Nat) (a : State) :
    effect (writeAt s k le i) a =
      some ((),⟨a.extent,(span s k le i).write 0 a.bytes⟩) := by
  rw [writeAt,(codec k).2.2]
  rfl

theorem writes_eq (s : Setup) (k : Element) (le : Bool) (indices : List Nat) (a : State) :
    effect (writes s k le indices) a =
      some ((),⟨a.extent,stores s k le indices a.bytes⟩) := by
  induction indices generalizing a with
  | nil => rfl
  | cons i indices ih =>
    change effect ((writeAt s k le i).bind fun _ => writes s k le indices) a = _
    rw [Flow.Linear.sequence,write_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [ih]
    rfl

theorem split {xs ys : List Nat} :
    Trace (writes s k le (xs ++ ys)) a () t ↔
      ∃ mid, Trace (writes s k le xs) a () mid ∧ Trace (writes s k le ys) mid () t :=
  Flow.Series.trace_append

theorem stores_preserve {xs : List Nat} (run : Trace (writes s k le xs) a () t)
    (zero : ZeroBlock a.bytes) :
    t.extent = a.extent ∧ ZeroBlock t.bytes ∧
      ∀ id, id ≠ bufferId → ∀ i, t.bytes id i = a.bytes id i := by
  rw [Trace,trace_iff,writes_eq] at run
  cases run
  exact ⟨rfl,stores_zero zero _ _ _ _,fun _ other => stores_frame _ _ _ _ _ other⟩

end JsProof.Test262.TypedArrayResizeComposition
