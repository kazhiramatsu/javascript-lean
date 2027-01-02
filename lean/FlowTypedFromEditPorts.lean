import FlowLinearOptional
import FlowTypedFromEditImage

/-! Use the same checked store in both initialisation via set and
the writes scheduled by from. Calls to the constructor preserve the
actual argument list for the final ordering observation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEditComposition
open TypedFromEdit
open TypedStaticEdit (Image)
open Objects.TypedArrays.Static (Phase End)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedStaticGate.Id (ctor src typed fromFn)
variable {h t : Memory} {p : TypedFromEdit.Program} {q : Config} {le : Bool}

def put (q : Config) (le : Bool) (id k : Nat) (v : V) :
    Code Memory (Objects.Completion Unit) :=
  require (id = q.target) <|
    match v with
    | .primitive (.number x) => .read fun h =>
      paint h.extra.dest (q.layout le) k (.number x) fun a =>
        .write (saved h a k v) (.done (.normal ()))
    | _ => .blocked "non-number input"

theorem put_effect (q : Config) (le : Bool) (id k : Nat) (v : V) (h : Memory) :
    effect (put q le id k v) h = TypedFromEdit.put q le h id k v := by
  unfold put TypedFromEdit.put
  rw [require]
  by_cases yes : id = q.target
  · rw [ite_eq_left yes,decide_eq_true yes]
    cases v with
    | object | symbol => rfl
    | primitive d =>
      cases d with
      | number x =>
        rw [effect,paint_effect]
        dsimp only
        apply Flow.Linear.continue_eq
        intro a; rfl
      | _ => rfl
  · rw [ite_eq_right yes,decide_eq_false yes]; rfl

def construct (q : Config) (fn : Nat) (args : List V) : Code Memory (Objects.Completion V) :=
  require (fn = ctor) <| .read fun h =>
    .write (emit h (.built args)) (.done (.normal (.object q.target)))

theorem construct_effect (q : Config) (fn : Nat) (args : List V) (h : Memory) :
    effect (construct q fn args) h = TypedFromEdit.construct q h fn args := by
  rw [construct,Flow.Linear.require_eq,TypedFromEdit.construct]
  apply Flow.Linear.continue_eq
  intro a; rfl

def port (q : Config) (le : Bool) : Flow.TypedSequence.Port State where
  length _ := .blocked "iterable inputs only"
  construct := construct q
  put := put q le

theorem models (q : Config) (le : Bool) :
    Flow.TypedSequence.Models (port q le) (ops q le) :=
  ⟨fun _ _ => rfl,construct_effect q,put_effect q le⟩

def initPort (p : TypedFromEdit.Program) (le : Bool) : Flow.TypedTransfer.Port State :=
  { Flow.TypedTransfer.standard (setup p le) with put := put p.config le }

theorem init_models (p : TypedFromEdit.Program) (le : Bool) :
    Flow.TypedTransfer.Models (initPort p le) (setup p le) :=
  let base := Flow.TypedTransfer.standard_models (setup p le)
  ⟨base.fire,base.number,base.box,put_effect p.config le,base.copy⟩

end JsProof.Test262.TypedFromEditComposition
