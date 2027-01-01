import FlowClassCall
import Test262PrivateScopeOperation

/-!
Reuse private-reference operations with lexical function identities.
The function table is captured when entering the operation. A setter
updates the actual receiver, and its result is discarded by writeSlot.
A fault is diagnosed from the pre-call slot, including its owner.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

def setter (r : ObjectId) (v : Datum) (ret : Bool) : ClassFlow.Operation Datum :=
  Flow.ObjectEffect.normal (Flow.ObjectEffect.lift fun h =>
    Objects.set inert h r backing (.primitive v) (.object r) h.nodes.length) fun
    | true => .done (.normal (if ret then v else .undef))
    | false => .blocked "backing store rejected"

def applyBody (r : ObjectId) (v : Datum) : FunctionBody → ClassFlow.Operation Datum
  | .literal (.constant d) => .done (.normal d)
  | .literal .harness => .read fun h =>
      let out := throwHarness h []
      .write out.2 (.done out.1)
  | .setter ret => setter r v ret

def expandSlots (fs : Functions) : Flow.Expansion Store ClassFlow.Dispatch ClassFlow.Reply :=
  fun q => ClassFlow.choose (lookup q.method fs) (applyBody q.receiver q.argument)

abbrev slots (fs : Functions) := Flow.plain (expandSlots fs)

theorem setter_iff {fs : Functions} {r : ObjectId} {v : Datum} {ret : Bool} :
    Implements (slots fs) (setter r v ret) (store ret r v) := by
  intro h out t
  rw [setter,Flow.ObjectEffect.normal_iff,store]
  constructor
  · rintro ⟨status,u,first,rest⟩
    rw [Flow.ObjectEffect.lift,Runs.action_iff] at first
    rw [first]
    cases status with
    | false => cases rest
    | true =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
      rfl
  · cases first : Objects.set inert h r backing (.primitive v) (.object r) h.nodes.length with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨status,u⟩ := pair
      cases status with
      | normal ok =>
        cases ok with
        | false => intro bad; cases bad
        | true =>
          intro done; cases done
          exact ⟨true,_,Runs.action_iff.mpr first,.done⟩
      | _ => intro bad; cases bad

theorem calls (fs : Functions) : ClassFlow.Invokes (slots fs) 1 (applyFn fs) := by
  intro id r v
  apply Implements.send (ready := fun _ => trivial)
  intro h out t
  change Runs (slots fs) (ClassFlow.choose (lookup id fs) (applyBody r v)) h out t ↔ _
  rw [applyFn]
  cases lookup id fs with
  | none => exact Implements.blocked _
  | some body =>
    cases body with
    | setter => exact setter_iff
    | literal code =>
      cases code with
      | constant => exact Implements.done _
      | harness =>
        rw [ClassFlow.choose,applyBody,Runs.read_iff,Runs.write_iff,Runs.done_iff]
        change _ ↔ some (throwHarness h []) = some (out,t)
        rw [Option.some.injEq,ClassFlow.pair_iff]

def raw (r : Request) : ClassFlow.Operation Datum :=
  match r.op with
  | .read => ClassFlow.readSlot 1 r.address
  | .write value => ClassFlow.writeSlot 1 r.address value
  | .call => ClassFlow.callSlot 1 r.address .undef

theorem raw_iff (r : Request) (fs : Functions) :
    Implements (slots fs) (raw r) (r.raw fs) := by
  intro h out t
  rw [raw,Request.raw]
  cases r.op with
  | read => exact ClassFlow.read_slot_with (calls fs) _
  | write v => exact ClassFlow.write_slot_with (calls fs) _ v
  | call => exact ClassFlow.call_slot_with (calls fs) _ .undef

def operate (r : Request) : ProgramStep Reply :=
  .read fun h =>
  (raw r).bind fun
    | .normal d => .done (.value (if r.returns then d else .undef))
    | .throwValue _ => .blocked "unexpected harness exception"
    | .typeError => ClassFlow.choose (diagnose (findSlot h r.address) r.op)
        (fun reason => .done (.error reason))

theorem operation_iff {r : Request} {fs : Functions} {h t : Store} {out : Reply} :
    Runs (slots fs) (operate r) h out t ↔ Executed r fs h out t := by
  rw [operate,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨c,u,first,rest⟩
    have run := (raw_iff r fs).mp first
    cases c with
    | throwValue => cases rest
    | normal =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
      exact .normal run
    | typeError =>
      obtain ⟨_,cause,last⟩ := ClassFlow.choose_iff.mp rest
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
      exact .failed run cause
  · intro ok
    cases ok with
    | normal run => exact ⟨_,_,(raw_iff r fs).mpr run,.done⟩
    | failed run cause =>
      exact ⟨_,_,(raw_iff r fs).mpr run,ClassFlow.choose_iff.mpr ⟨_,cause,.done⟩⟩

theorem executed_iff {r : Request} {fs : Functions} {h t : Store} {out : Reply} :
    Runs (slots fs) (operate r) h out t ↔ r.execute fs h = some (out,t) := by
  rw [operation_iff]
  refine ⟨?_,executed⟩
  intro ok
  rw [Request.execute]
  cases ok with
  | normal run => rw [run]; rfl
  | failed run cause =>
    rw [run]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [cause]; rfl

end JsProof.Test262.Classes.ScopeFlow
