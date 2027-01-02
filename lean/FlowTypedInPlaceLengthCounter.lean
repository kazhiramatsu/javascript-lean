import FlowTypedInPlaceLengthGetter

/-! Track ordinary length accesses separately from integer indices.
In a swap, both reads and both writes use certified numeric keys. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceLengthComposition
open TypedInPlaceLength
open TypedArrayFamily (Factory Features)
open Objects.TypedArrays (Element Witness)
open Objects.Assign (lengthKey)
open TypedArrayStates (target)
open TypedCallbackLength (Shadow installed parent concrete ownBase)
open GeneratorMeta (num)
open ByteConversions (Column)
open DataViewFlow (Trace)
open Flow.Linear (Code)
variable {e : Element} {w : Witness} {le : Bool} {area : TypedInPlaceLength.Area}
  {s t : Objects.DataViews.History} {xs : Column} {a b i n : Nat} {p : TypedInPlaceLength.Program}
open TypedSwapComposition (Pairs pairs_iff)
open Flow.Linear (effect sequence)

def scan : Nat → Nat → Code Nat Unit
  | _,0 => .done ()
  | i,n+1 => .read fun before => .write (visit i before) (scan (i+1) n)

theorem scanned (i n a : Nat) : effect (scan i n) a = some ((),linear i n a) := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    rw [scan,linear,effect,effect]
    exact ih _ _

def passes (first second : Nat) :=
  (scan 0 first).bind fun _ => scan 0 second

theorem passes_iff : Trace (passes i n) a () b ↔ linear 0 n (linear 0 i a) = b := by
  rw [Trace,Flow.Linear.trace_iff,passes,sequence,scanned]
  change effect (scan 0 n) (linear 0 i a) = some ((),b) ↔ _
  rw [scanned]
  exact ⟨fun eq => (Prod.mk.inj (Option.some.inj eq)).2,by rintro rfl; rfl⟩

theorem watched_iff : Pairs w le n i s t ∧ a = b ↔ Watched w le n i s t a b := by
  constructor
  · rintro ⟨run,rfl⟩
    exact silent (pairs_iff.mp run) _
  · intro old
    induction old with
    | done => exact ⟨.done,rfl⟩
    | more go pair _ ih =>
      rw [turnover,ignored pair.right,ignored pair.left,ignored pair.right,ignored pair.left] at ih
      exact ⟨.next go (TypedSwapComposition.paired_iff.mpr pair) ih.1,ih.2⟩

end JsProof.Test262.TypedInPlaceLengthComposition
