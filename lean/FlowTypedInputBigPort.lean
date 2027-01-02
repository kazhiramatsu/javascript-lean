import FlowTypedInputCellsImage
import FlowTypedArrayBigConversionCast
import Test262TypedInputBig

/-! Reuse the numeric-index ToBigInt plan. The syntax exception is
allocated on the ordinary heap, whereas the type error leaves that
heap unchanged. No failed conversion adds an element to the column. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputBigComposition
open TypedInputBig
open TypedInputCells (Memory)
open TypedInputHooks (route)
open TypedInput (request)
open TypedSetBigInt (Command Answer)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits bigints)
open Flow.Linear (Code effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {p : TypedInputBig.Program} {e : Element} {h t : Memory}
  {out : End TypedInputCells.State} {s : Carrier} {f : Factory} {ans : Answer} {xs : List V}
open Flow.Linear (lookup_eq continue_eq)
open TypedArrayBigConversionComposition (primitive primitive_iff)

theorem primitive_effect {W : Type} (v : V) (h : W) :
    effect (primitive v) h = (BigIntConversion.toBigInt v).map fun result => (result,h) := by
  cases v with
  | primitive d =>
    cases d with
    | text units =>
      rw [primitive,BigIntConversion.toBigInt,BigIntConversion.fromText]
      cases BigIntText.parse units <;> rfl
    | _ => rfl
  | _ => rfl

def write (dst i : Nat) (v : V) : Code Memory (Objects.Completion Unit) :=
  .read fun h => fetch h.extra.place fun a =>
    require (a.target = dst ∧ i = h.extra.raw.length ∧ i < a.count) <|
      (primitive v).bind fun
      | .value z => .write {h with extra := {h.extra with raw := h.extra.raw ++ [.big z]}}
          (.done (.normal ()))
      | .syntaxError => Flow.Linear.emit thrown
      | .typeError => .done .typeError
      | _ => .blocked "unsupported conversion outcome"

theorem write_effect (dst i : Nat) (v : V) (h : Memory) :
    effect (write dst i v) h = put h dst i v := by
  rw [write,effect,put]
  apply lookup_eq
  intro a
  rw [Flow.Linear.require_eq]
  apply continue_eq
  intro _
  rw [sequence,primitive_effect]
  cases BigIntConversion.toBigInt v with
  | none => rfl
  | some answer => cases answer <;> rfl

theorem type_error {dst i : Nat} {a : TypedInputCells.Place} (n : Values.Number)
    (here : h.extra.place = some a)
    (ready : a.target = dst ∧ i = h.extra.raw.length ∧ i < a.count) :
    Trace (write dst i (.primitive (.number n))) h .typeError h := by
  rw [Trace,Flow.Linear.trace_iff,write_effect,put,here]
  dsimp only [Bind.bind,Option.bind,guard]
  rw [ite_eq_left ready]
  rfl

def port (s : Carrier) : Flow.TypedSequence.Port TypedInputCells.State :=
  {TypedInputCellsComposition.port true (TypedInputHooks.call .direct s) with put := write}

theorem models (s : Carrier) :
    Flow.TypedSequence.Models (port s) (shared (TypedInputBig.machine s)) :=
  ⟨TypedInputCellsComposition.size_effect _,fun _ _ _ => rfl,write_effect⟩

end JsProof.Test262.TypedInputBigComposition
