import FlowClassStringGlobalRead
import FlowClassRegExpDirectionFile
import Test262RegExpDirectionalVar

/-! Project global variables beside the shared heap. A pattern cell
    stores both its object identity and the compiled literal. Even the
    first read after initialization checks the heap again. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectionalVar.BindingFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch insist expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpDirectional (Expected)
open RegExpDirectional.DirectionFlow (create create_iff exec exec_iff send send_iff
  exact_exec exact_send inspectPlan inspect_iff inspect_exact)
open StringBoundGlobal

def heap : Flow.Linear.Cell Env World :=
  ⟨Env.heap,fun e t => {e with heap := t},fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

def make : Init → Code Cell
  | .input s => insist (Strings.allowed s) (.done (.input s))
  | .pattern p => (create p).bind fun x => .done (.pattern p x)

theorem make_iff {h expr value t} :
    Runs machine (make expr) h value t ↔ Evaluated h expr value t := by
  constructor
  · intro hit
    cases expr with
    | input s =>
      rw [make,insist] at hit
      cases eq : Strings.allowed s <;> rw [eq] at hit <;> cases hit
      exact .input (Strings.allowed_iff.mp eq)
    | pattern p =>
      obtain ⟨x,w,built,done⟩ := Runs.bind_iff.mp hit
      cases done
      exact .pattern (create_iff.mp built)
  intro proof
  cases proof with
  | input ok =>
    rw [make,insist,ite_eq_left (Strings.allowed_iff.mpr ok)]
    exact .done
  | pattern ok => exact .bind (create_iff.mpr ok) .done

theorem make_exact {h expr value t} :
    init h expr = some (value,t) ↔ Evaluated h expr value t := by
  refine ⟨evaluated,?_⟩
  intro proof
  cases proof with
  | input ok => rw [init,ite_eq_left (Strings.allowed_iff.mpr ok)]
  | pattern ok => dsimp only [init]; rw [ok.1]

abbrev Command := Flow.Linear.Code Env

def publish (name : String) (expr : Init) : Command Unit :=
  (heap.embed (make expr)).bind fun v =>
    (heap.embed (GlobalFlow.assign (key name) v.value)).bind fun _ =>
      .read fun e => .write {e with cells := (name,v)::e.cells} (.done ())

theorem publish_iff {e name expr g} :
    Runs machine (publish name expr) e () g ↔ Installed e name expr g := by
  rw [publish,Runs.bind_iff]
  constructor
  · rintro ⟨v,u,first,rest⟩
    obtain ⟨t,ran,rfl⟩ := heap.frame.mp first
    obtain ⟨_,u,write,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨z,set,rfl⟩ := heap.frame.mp write
    rw [Runs.read_iff,Runs.write_iff] at last
    cases last
    exact ⟨v,t,make_iff.mp ran,fun _ => GlobalFlow.placed_iff.mp set,rfl⟩
  rintro ⟨v,t,ran,write,stored⟩
  refine ⟨v,_,heap.frame.mpr ⟨t,make_iff.mpr ran,rfl⟩,
    .bind (heap.frame.mpr ⟨g.heap,GlobalFlow.placed_iff.mpr (write false),rfl⟩) ?_⟩
  rw [Runs.read_iff,Runs.write_iff]
  have same : Env.mk g.heap ((name,v)::e.cells) = g := by rw [← stored]
  rw [← same]
  exact .done

theorem publish_exact {e name expr g} :
    install e name expr = some g ↔ Installed e name expr g := by
  refine ⟨installed,?_⟩
  rintro ⟨v,t,ran,write,stored⟩
  have made := make_exact.mpr ran
  have put := GlobalFlow.assigned.mp (GlobalFlow.placed_iff.mpr (write false))
  rw [install,made]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [put,← stored]
  rfl

end JsProof.Test262.RegExpDirectionalVar.BindingFlow
