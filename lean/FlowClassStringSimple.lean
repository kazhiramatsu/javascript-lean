import FlowClassLinearScope
import FlowClassSearchBind
import FlowClassLinearFallback
import Test262StringState

/-! Allocate symbols, wrappers, arrays, and plain objects. The heap
    includes both the ordered object storage and the primitive slot tables. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringScripts.StringFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open Flow.Linear.Gate (changed)
open Flow.Linear (effect_of_implements)
abbrev V := Objects.Value
abbrev Code := Flow.Linear.Code World
abbrev OutcomeCode (A : Type) := Code (Objects.Completion A)

def issue : Code V := emit fun h => (.symbol (13+h.extra.issued),
  {h with extra.issued := h.extra.issued+1})

def primitive : Atom → Code V
  | .datum d => .done (.primitive d)
  | .symbol none => issue
  | .symbol (some d) => fetch (codec.render d) (fun _ => issue)

theorem primitive_effect (x h) : effect (primitive x) h = atom x h := by
  cases x with
  | datum => rfl
  | symbol desc =>
    cases desc with
    | none => rfl
    | some d =>
      rw [primitive,atom]
      dsimp only
      cases codec.render d <;> rfl

def allocate (o : Object) : Code ObjectId := emit fun h => h.allocate o

def object (o : Object) := (allocate o).bind fun i => .done (Objects.Value.object i)

def wrap (v : V) : Code V :=
  if Strings.nullish v then object (proto 0)
  else fetch (wrapperPrototype v) fun p =>
    (allocate (proto p)).bind fun i =>
      .read fun u => .write {u with extra.wrappers := (i,v) :: u.extra.wrappers}
        (.done (.object i))

def list (entry : Option Datum) : Code V :=
  let slots := match entry with
    | none => []
    | some d => [some (Objects.Value.primitive d)]
  fetch (Arrays.literal (some 1) slots) fun o =>
  (allocate o).bind fun i => .read fun t =>
  .write {t with extra.arrays := (i,entry) :: t.extra.arrays} (.done (.object i))

def basic : Simple → Code V
  | .atom x => primitive x
  | .boxed x => (primitive x).bind wrap
  | .bare flag => object (if flag then {} else proto 0)
  | .array entry => list entry

theorem basic_effect (x h) : effect (basic x) h = simple x h := by
  cases x with
  | atom a => exact primitive_effect a h
  | boxed a =>
    rw [basic,simple]
    apply receiving (primitive_effect a h)
    intro v t
    dsimp only [wrap]
    cases Strings.nullish v with
    | true => rfl
    | false =>
      cases wrapperPrototype v <;> rfl
  | bare => rfl
  | array entry =>
    dsimp only [basic,simple,list]
    apply Reads.visit
    intros
    rfl

end JsProof.Test262.StringScripts.StringFlow
