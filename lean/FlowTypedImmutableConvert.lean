import FlowLinearFetch
import FlowDataViewEvents
import Test262TypedImmutableGateConvert

/-! Harness argument conversion is element-dependent. A successful
conversion alone does not imply that its image is the encoding of a
nonnegative integer, so retain this part of the source judgement. -/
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
open Flow (Runs)
open Flow.Linear (fetch fetch_runs)
open ForOf.Resize (scalar)
open TypedArrayResize (format)
open TypedImmutableGate (Converted)

def cast (e : Element) (x : Datum) : Code Unit Datum :=
  if (format e).big then
    fetch (BigIntConversion.toBigInt (.primitive x)) fun
      | .value z => .done (.big z)
      | _ => .blocked "invalid BigInt cell"
  else
    fetch (TypedArrayWrite.scalar false x) fun
      | .normal y => .done y
      | _ => .blocked "invalid numeric cell"

theorem cast_iff : Trace (cast e x) () (scalar e n) () ↔
    ((format e).big = true → BigIntConversion.Converted (.primitive x) (.value (Int.ofNat n))) ∧
    ((format e).big = false → TypedArrayWrite.scalar false x = some (.normal (.number (.ofNat n)))) := by
  rw [Trace,Flow.VM.execution_iff,cast,scalar]
  cases flag : (format e).big with
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide),fetch_runs]
    constructor
    · rintro ⟨v,ok,run⟩
      cases v <;> cases run
      exact ⟨fun no => (nomatch no),fun _ => ok⟩
    · exact fun ok => ⟨_,ok.2 rfl,.done⟩
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,fetch_runs]
    constructor
    · rintro ⟨v,ok,run⟩
      cases v <;> cases run
      exact ⟨fun _ => BigIntConversion.conversion_iff.mp ok,fun no => nomatch no⟩
    · exact fun ok => ⟨_,BigIntConversion.conversion_iff.mpr (ok.1 rfl),.done⟩

def convert (e : Element) : Column → Code Unit Column
  | [] => .done []
  | x::xs => (cast e x).bind fun y =>
    (convert e xs).bind fun ys => .done (y::ys)

def ValuesOf (e : Element) (xs ys : Column) :=
  Trace (convert e xs) () ys () ∧ ∀ y ∈ ys, ∃ n, y = scalar e n

theorem values_iff : ValuesOf e xs ys ↔ Converted e xs ys := by
  constructor
  · rintro ⟨run,kind⟩
    rw [Trace,Flow.VM.execution_iff] at run
    induction xs generalizing ys with
    | nil => cases run; exact .nil
    | cons x xs ih =>
      obtain ⟨y,⟨⟩,first,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨zs,⟨⟩,next,last⟩ := Runs.bind_iff.mp rest
      cases last
      obtain ⟨n,rfl⟩ := kind y (.head _)
      obtain ⟨big,num⟩ := cast_iff.mp (Flow.VM.execution_iff.mpr first)
      exact .cons big num (ih next fun z member => kind z (.tail _ member))
  · intro converted
    induction converted with
    | nil => exact ⟨Flow.VM.execution_iff.mpr .done,fun _ h => nomatch h⟩
    | @cons x n xs ys big num _ ih =>
      refine ⟨Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
        ⟨_,(),Flow.VM.execution_iff.mp (cast_iff.mpr ⟨big,num⟩),
          Runs.bind_iff.mpr ⟨_,(),Flow.VM.execution_iff.mp ih.1,.done⟩⟩),?_⟩
      intro z member
      cases member with
      | head => exact ⟨n,rfl⟩
      | tail _ rest => exact ih.2 z rest

end JsProof.Test262.ImmutableTrial
