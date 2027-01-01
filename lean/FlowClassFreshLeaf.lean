import FlowClassCall
import Test262ClassFreshMethod

/-!
A method can forward to the next home object. The restricted profile
allows that second body to read or update data, but not to forward again.
Demand the proper normal result for each public data operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {sys : ClassFlow.System} {h t : Store} {r : ObjectId}
  {v : Datum} {label : String}

def load (r : ObjectId) (label : String) : ClassFlow.Operation Datum :=
  ClassFlow.choose (nameKey label) fun k =>
  Flow.ObjectEffect.normal (Flow.ObjectEffect.lift (fun h =>
    Objects.get noCalls h r k (.object r) h.nodes.length)) fun
    | .primitive d => .done (.normal d)
    | _ => .blocked "expected primitive data"

theorem load_iff :
    Implements sys (load r label) (fun h => loadData h r label) := by
  intro h out t
  dsimp only [load,loadData]
  cases nameKey label with
  | none => exact Implements.blocked _
  | some k =>
    rw [ClassFlow.choose,Flow.ObjectEffect.normal_iff]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    constructor
    · rintro ⟨x,_,ran,last⟩
      rw [Flow.ObjectEffect.lift,Runs.action_iff] at ran
      rw [ran]
      cases x <;> cases last
      rfl
    · cases got : Objects.get noCalls h r k (.object r) h.nodes.length with
      | none => intro bad; cases bad
      | some pair =>
        obtain ⟨result,next⟩ := pair
        cases result with
        | normal x =>
          intro ok
          cases x <;> cases ok
          exact ⟨_,_,Runs.action_iff.mpr got,.done⟩
        | _ => intro bad; cases bad

def save (r : ObjectId) (label : String) (v : Datum) : ClassFlow.Operation Datum :=
  ClassFlow.choose (nameKey label) fun k =>
  Flow.ObjectEffect.normal (Flow.ObjectEffect.lift (fun h =>
    Objects.set noCalls h r k (.primitive v) (.object r) h.nodes.length)) fun
    | true => .done (.normal .undef)
    | false => .blocked "expected a successful public write"

theorem save_iff :
    Implements sys (save r label v) (fun h => saveData h r label v) := by
  intro h out t
  constructor
  · intro op
    obtain ⟨k,key,ran⟩ := ClassFlow.choose_iff.mp op
    obtain ⟨b,_,set,last⟩ := Flow.ObjectEffect.normal_iff.mp ran
    cases b <;> cases last
    dsimp only [saveData]
    rw [key]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [Flow.ObjectEffect.lift,Runs.action_iff] at set
    rw [set]
    rfl
  · intro ok
    obtain ⟨k,key,write,eq⟩ := stored ok
    dsimp only at eq
    subst out
    exact ClassFlow.choose_iff.mpr ⟨k,key,Flow.ObjectEffect.normal_iff.mpr
      ⟨true,t,Runs.action_iff.mpr (set_iff.mp write),.done⟩⟩

def leaf (r : ObjectId) (arg : Datum) : Fresh.Body → ClassFlow.Operation Datum
  | .constant d => .done (.normal d)
  | .argument => .done (.normal arg)
  | .harness => .read fun h =>
    let out := throwHarness h []
    .write out.2 (.done out.1)
  | .data name => load r name
  | .save name => save r name arg
  | _ => .blocked "expected a leaf method"

theorem leaf_iff (r : ObjectId) (arg : Datum) (b : Fresh.Body) :
    Implements sys (leaf r arg b) (fun h => Fresh.leaf h r arg b) := by
  cases b with
  | constant | argument => exact Implements.done _
  | harness =>
    intro h out t
    rw [leaf,Runs.read_iff,Runs.write_iff,Runs.done_iff]
    change _ ↔ some (throwHarness h []) = some (out,t)
    rw [Option.some.injEq,ClassFlow.pair_iff]
  | data => exact load_iff
  | save => exact save_iff
  | _ => exact Implements.blocked _

def superMethod (fn : Closure) (r : ObjectId) (key : String) (arg : Datum) :
    ClassFlow.Operation Datum :=
  ClassFlow.fetch (fun h => h.node fn.home) fun home =>
  ClassFlow.choose home.prototype fun parent =>
  ClassFlow.fetch (fun h => publicMethod h parent key) fun id =>
    ClassFlow.send 0 id r arg

def body (fn : Closure) (r : ObjectId) (arg : Datum) : ClassFlow.Operation Datum :=
  match fn.item.body with
  | .parent key => superMethod fn r key .undef
  | .saveParent label key =>
    Flow.ObjectEffect.next (superMethod fn r key arg) fun d => save r label d
  | b => leaf r arg b

def expandSlots (fs : Functions) : Flow.Expansion Store ClassFlow.Dispatch ClassFlow.Reply :=
  fun q => ClassFlow.choose (lookup q.method fs) fun fn =>
    match q.depth with
    | 0 => leaf q.receiver q.argument fn.item.body
    | 1 => body fn q.receiver q.argument
    | _ => .blocked "unexpected method depth"

abbrev slots (fs : Functions) := Flow.plain (expandSlots fs)

end JsProof.Test262.Classes.FreshFlow
