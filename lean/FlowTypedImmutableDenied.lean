import FlowTypedImmutablePerform
import FlowTypedImmutablePrepare
import Test262TypedImmutableGateRun

/-! The same transferred block rejects mutation while remaining
readable. This holds even on an empty array. No comparison or offset
conversion can affect the resulting heap after a denial. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableTrial
open Objects.TypedArrays.Immutable (Access World Protection Method)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes zeros)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open ByteConversions (Column)
open TypedArrayFamily (Family Factory Features)
variable {e : Element} {le : Bool} {m : Method} {w : World} {n i : Nat}
  {s t : Bytes} {xs ys : Column} {x : Datum}
open TypedImmutableGate (Denied Rejected full slots)
open Flow.TypedLocks (Realm inspect inspect_iff enter enter_iff Hooks perform stops)

def realm (e : Element) (n : Nat) : Realm World :=
  ⟨fun _ => slots e n,World.load,World.locked⟩

def Denial (m : Method) (e : Element) (n : Nat) (w : World) :=
  Trace (enter (realm e n) m (.object 3)) w (.denied .immutable) w ∧
  Trace (inspect (realm e n) .read (.object 3)) w (.valid (full e n 1)) w

theorem denied_iff : Denial m e n w ↔ Denied m e n w := by
  constructor
  · rintro ⟨denied,allowed⟩
    have reason := (enter_iff.mp denied).1
    refine ⟨reason,?_,?_⟩
    · intro h body offset
      change Objects.TypedArrays.Immutable.perform
        (Objects.TypedArrays.Immutable.enter ((realm e n).slots w) ((realm e n).load w)
          ((realm e n).locked w) m (.object 3)) h body offset = _
      rw [reason]; rfl
    · have read := (inspect_iff.mp allowed).1
      exact congrArg Objects.TypedArrays.Immutable.Result.completion read
  · intro ok
    refine ⟨enter_iff.mpr ⟨ok.reason,rfl⟩,inspect_iff.mpr ⟨?_,rfl⟩⟩
    have read := ok.readable
    change Objects.TypedArrays.Immutable.check (slots e n) w.load w.locked .read (.object 3)
      = .valid (full e n 1)
    cases eq : Objects.TypedArrays.Immutable.check (slots e n) w.load w.locked .read (.object 3) <;>
      rw [eq] at read <;> cases read
    rfl

def constant {S : Type} (e : Element) (n : Nat) (w : World) : Realm (Objects.Heap S) :=
  ⟨fun _ => slots e n,fun _ => w.load,fun _ => w.locked⟩

theorem prevented {S A : Type} {h t : Objects.Heap S} {out : Objects.Completion A}
    (denied : Denial m e n w) (c : Hooks S A) :
    Trace (perform (constant e n w) m (.object 3) c) h out t ↔ out = .typeError ∧ t = h :=
  stops (enter_iff.mpr ⟨(denied_iff.mp denied).reason,rfl⟩) c

def Rejection (m : Method) (e : Element) (le : Bool) (xs : Column) :=
  ∃ w, Moved e le xs w ∧ Denial m e xs.length w

theorem rejection_iff : Rejection m e le xs ↔ Rejected m e le xs :=
  ⟨fun ⟨w,load,denied⟩ => ⟨w,moved_iff.mp load,denied_iff.mp denied⟩,
    fun ok => let ⟨w,load,denied⟩ := ok.result
              ⟨w,moved_iff.mpr load,denied_iff.mpr denied⟩⟩

end JsProof.Test262.ImmutableTrial
