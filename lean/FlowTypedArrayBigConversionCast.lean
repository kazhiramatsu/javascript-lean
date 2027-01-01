import FlowLinearFetch
import FlowTypedCallbackWriteElement
import Test262TypedArrayBigStep

/-! Direct indexed writes use ToBigInt. A Number is always rejected,
including every possible Number result of the pure power expression.
No capacity check or mutation is reached until conversion succeeds. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayBigConversionComposition
open TypedArrayBigConversion
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine expansion fetch require)
open Flow (Runs)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S}
  {n : Values.Number} {x : Operand} {answer : Verdict}
variable {W : Type} {h k : W} {r : BigIntConversion.Result}

def primitive (v : Objects.Value) : Code W BigIntConversion.Result :=
  match v with
  | .primitive (.text text) =>
    match BigIntText.parse text with
    | some z => .done (.value z)
    | none => .done .syntaxError
  | _ => fetch (BigIntConversion.toBigInt v) .done

theorem primitive_iff {v : Objects.Value} :
    Runs machine (primitive v) h r k ↔ BigIntConversion.Converted v r ∧ h = k := by
  rw [← BigIntConversion.conversion_iff]
  cases v with
  | object | symbol => rw [primitive,Flow.Linear.fetch_done]; intro _ eq; cases eq
  | primitive d =>
    cases d with
    | text text =>
      rw [primitive,BigIntConversion.toBigInt,BigIntConversion.fromText]
      cases BigIntText.parse text <;> rw [Runs.done_iff,Option.some.injEq]
    | _ => rw [primitive,Flow.Linear.fetch_done]; intro _ eq; cases eq

def convert : Operand → Code W BigIntConversion.Result
  | .literal value => primitive value
  | .power .. => .done .typeError

theorem convert_iff :
    Runs machine (convert x) h r k ↔ Output x r ∧ h = k := by
  rw [← output_iff]
  cases x with
  | literal =>
    rw [convert,primitive_iff,← BigIntConversion.conversion_iff]; exact Iff.rfl
  | power => rw [convert,Runs.done_iff,TypedArrayBigConversion.convert,Option.some.injEq]

theorem powers (base exponent arbitrary : Values.Number) :
    Runs machine (convert (.power base exponent)) h r k ↔
      Runs machine (primitive (.primitive (.number arbitrary))) h r k := Iff.rfl

def store (c : Layout) (n : Values.Number) (x : Operand) :
    Code (TypedArrayWrite.State S) Verdict :=
  (convert x).bind fun result => match result with
  | .value z => (TypedWriteComposition.commit c n (.big z)).bind fun _ => .done .success
  | .typeError => .done .typeError
  | .syntaxError => .done .syntaxError
  | _ => .blocked "unreachable immediate ToBigInt result"

theorem store_iff :
    Runs machine (store c n x) s answer t ↔ Write c s n x answer t := by
  rw [store,Runs.bind_iff]
  constructor
  · rintro ⟨result,_,cast,done⟩
    obtain ⟨out,rfl⟩ := convert_iff.mp cast
    cases result with
    | value z =>
      obtain ⟨⟨⟩,_,changed,returned⟩ := Runs.bind_iff.mp done
      cases returned
      exact .success out (TypedWriteComposition.commit_iff.mp (Flow.VM.execution_iff.mpr changed))
    | typeError => cases done; exact .typeError out
    | syntaxError => cases done; exact .syntaxError out
    | _ => cases done
  · intro written
    cases written with
    | success cast changed =>
      exact ⟨_,_,convert_iff.mpr ⟨cast,rfl⟩,Runs.bind_iff.mpr
        ⟨(),_,Flow.VM.execution_iff.mp (TypedWriteComposition.commit_iff.mpr changed),.done⟩⟩
    | typeError cast | syntaxError cast => exact ⟨_,_,convert_iff.mpr ⟨cast,rfl⟩,.done⟩

theorem abrupt (done : Runs machine (store c n x) s answer t) (bad : answer ≠ .success) :
    t = s := (store_iff.mp done).unchanged bad

end JsProof.Test262.TypedArrayBigConversionComposition
