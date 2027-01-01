import FlowClassOrdinaryBuild
import FlowClassOrdinarySet
import Test262ComputedAccessStore

/-! The accessor request reads its closure from the live table.
    The trace captures the count before any increment. A throwing
    closure keeps that trace and allocates its error in the new heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedAccess.AccessFlow
open Objects (ObjectId Key Found Descriptor)
open ComputedOrder (Atom)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess

variable {f : Layout} {h t : Store}

structure Request where
  closure : ObjectId
  self : Objects.Value
  args : List Objects.Value

abbrev Reply := Objects.Completion Objects.Value
abbrev Command := Flow.Plan Store Request Reply

def expand : Flow.Expansion Store Request Reply
  | ⟨id,self,args⟩ =>
    .read fun s =>
    match Classes.lookup id s.extra.closures,args with
    | some (.read v),[] =>
      .write (push s id self []) (.done (.normal (value v)))
    | some .touch,[v] =>
      .write (push s id self [v]) (.read fun logged =>
        let n := logged.extra.count
        let state := {logged.extra with
          count := n + 1
          supported := logged.extra.supported && decide (n < 9007199254740991)}
        .write {logged with extra := state} (.done (.normal .undef)))
    | some (.unreachable _),_ =>
      .write (push s id self args) ((fresh {}).bind fun err => .done (.throwValue (.object err)))
    | _,_ =>
      .write {s with extra := {s.extra with supported := false}} (.done (.normal .undef))

abbrev machine := Flow.plain expand

def fire : Dispatcher State Request Reply :=
  fun id self args => .send ⟨id,self,args⟩

theorem dispatch : Dispatches machine fire invoke := by
  intro id self args
  apply Implements.send (fun _ => trivial)
  intro s out u
  dsimp only [machine,Flow.plain,expand]
  rw [Runs.read_iff,Option.some.injEq]
  unfold invoke
  cases Classes.lookup id s.extra.closures with
  | none => rw [Runs.write_iff,Runs.done_iff,Prod.mk.injEq]
  | some found =>
    cases found with
    | unreachable =>
      rw [Runs.write_iff,allocated,Runs.done_iff,Prod.mk.injEq]
    | read =>
      cases args <;> rw [Runs.write_iff,Runs.done_iff,Prod.mk.injEq]
    | touch =>
      cases args with
      | nil => rw [Runs.write_iff,Runs.done_iff,Prod.mk.injEq]
      | cons v rest =>
        cases rest with
        | nil =>
          rw [Runs.write_iff,Runs.read_iff,Runs.write_iff,Runs.done_iff,Prod.mk.injEq]
          rfl
        | cons => rw [Runs.write_iff,Runs.done_iff,Prod.mk.injEq]

end JsProof.Test262.ComputedAccess.AccessFlow
