import FlowLinearOptional
import FlowTypedFromEditImage
import FlowClassToPrimitiveExotic
import Test262TypedStaticEditConvert

/-! Coercion for effectful elements. Use the same VM dispatcher for
getter invocation and direct method calls. Preserve the original
layout across coercion but read the backing image after it returns. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticEditComposition
open TypedStaticEdit (Image Methods symbol)
open TypedFromEdit (Memory State saved)
open TypedFromEditComposition (paint paint_effect)
open TypedArrayWrite (Layout)
open Objects (Calls Heap)
open Objects.TypedArrays.Species (number)
open Flow.Linear (Code machine effect sequence continue_eq effect_of_implements fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open TypedSequencePlans (Handler)
variable {h t : Memory} {a : Image} {c : Layout} {i : Nat} {xs : List Nat}
  {ops : Methods} {m : Flow.Coercion.Methods State Empty Empty}

def operations (cb : Calls State) (test : Memory → V → Bool) : Methods where
  get h i k := Objects.get cb h i k (.object i) h.nodes.length
  callable := test
  call h f self args := match f with
    | .object i => some (cb i self args h)
    | _ => none

def methods (fire : Handler State) (test : Memory → V → Bool) :
    Flow.Coercion.Methods State Empty Empty where
  get i k := .read fun h => Flow.OrdinaryAccess.get fire i k (.object i) h.nodes.length
  callable := test
  call f self args := match f with
    | .object i => fire i self args
    | _ => .blocked "non-object call target"

theorem models {fire : Handler State} {cb : Calls State}
    (ok : Flow.OrdinaryAccess.Dispatches machine fire cb) (test : Memory → V → Bool) :
    Flow.Coercion.Models machine (methods fire test) (operations cb test) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i k h out t
    exact Flow.Runs.read_iff.trans (Flow.OrdinaryAccess.get_iff ok i k (.object i)
      h.nodes.length)
  · intro f self args
    cases f with
    | object i => exact ok i self args
    | _ => exact Flow.Effect.Implements.blocked _

def convert (m : Flow.Coercion.Methods State Empty Empty) (v : V) :
    Code Memory Values.Number :=
  (Flow.Coercion.run m symbol (some .number) v).bind fun
    | .normal (.primitive (.number n)) => .done n
    | _ => .blocked "expected numeric primitive"

theorem conversion (ok : Flow.Coercion.Models machine m ops) (v : V) (h : Memory) :
    effect (convert m v) h = TypedStaticEdit.convert ops h v := by
  rw [convert,sequence,effect_of_implements (Flow.Coercion.run_iff ok _ _ v),
    TypedStaticEdit.convert]
  apply continue_eq
  rintro ⟨answer,t⟩
  cases answer with
  | normal x =>
    cases x with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | _ => rfl

def put (m : Flow.Coercion.Methods State Empty Empty) (c : Layout) (id i : Nat) (v : V) :
    Code Memory (Objects.Completion Unit) :=
  require (id = c.id) <|
    (convert m v).bind fun n => .read fun h =>
      paint h.extra.dest c i (.number n) fun a =>
        .write (saved h a i v) (.done (.normal ()))

theorem put_effect (ok : Flow.Coercion.Models machine m ops) (c : Layout)
    (id i : Nat) (v : V) (h : Memory) :
    effect (put m c id i v) h = TypedStaticEdit.put ops c h id i v := by
  rw [put,require,TypedStaticEdit.put]
  by_cases yes : id = c.id
  · rw [ite_eq_left yes,decide_eq_true yes,sequence,conversion ok]
    dsimp only
    apply continue_eq
    rintro ⟨n,t⟩
    rw [effect,paint_effect]
    apply continue_eq
    intro a; rfl
  · rw [ite_eq_right yes,decide_eq_false yes]; rfl

theorem committed {v : V} {id : Nat} {r : Objects.Completion Unit}
    (ok : Flow.Coercion.Models machine m ops)
    (num : TypedArrayWrite.isBig c.view.element = false)
    (wrote : Trace (put m c id i v) h r t) :
    TypedStaticEdit.Committed ops c h id i v r t := by
  rw [Trace,Flow.Linear.trace_iff,put_effect ok] at wrote
  exact TypedStaticEdit.committed num wrote

end JsProof.Test262.TypedStaticEditComposition
