import FlowKeyedSchedule
import ObjectKeyedConsume

/-!
One request reads and updates the live keyed table. A rejected weak
key throws for insertion, yet reads and deletion return absence.
Removal and clear preserve the positions of tombstones.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedMethods
open Values Objects Flow.Linear
open Keyed (Table Entry Registered Request Read)
open KeyedGate (Trace)
variable {kind : Keyed.Kind} {reg : Registered} {id : ObjectId} {xs ys : Table}
  {req : Request} {out : Objects.Completion Objects.Value} {read : Read}
  {v : Objects.Value} {items more : List Objects.Value}


def method (reg : Registered) (kind : Keyed.Kind) (id : ObjectId) :
    Request → Code Table (Objects.Completion Objects.Value)
  | .store key value =>
    match Keyed.keyFor reg kind key with
    | none => .done .typeError
    | some k => .read fun entries =>
      .write (Keyed.write k (Keyed.recorded kind k value) entries) (.done (.normal (.object id)))
  | .get key =>
    insist kind.paired <| .read fun entries =>
      .done (.normal ((Keyed.search reg kind entries key).getD .undef))
  | .has key => .read fun entries =>
      .done (.normal (.primitive (.flag (Keyed.search reg kind entries key).isSome)))
  | .remove key =>
    match Keyed.keyFor reg kind key with
    | none => .done (.normal (.primitive (.flag false)))
    | some k => .read fun entries =>
      let found := (Keyed.lookup k entries).isSome
      .write (Keyed.erase k entries) (.done (.normal (.primitive (.flag found))))
  | .size =>
    if kind.weak then .blocked "weak collection has no size" else
      .read fun entries => .done (.normal (.primitive (.number (.ofNat (Keyed.size entries)))))
  | .clear =>
    if kind.weak then .blocked "weak collection cannot be cleared" else
      .read fun entries => .write (Keyed.clear entries) (.done (.normal .undef))

theorem method_eq (reg : Registered) (kind : Keyed.Kind) (id : ObjectId)
    (req : Request) (xs : Table) :
    effect (method reg kind id req) xs =
      (Keyed.run reg kind id xs req).map (fun r => (r.reply,r.table)) := by
  cases req with
  | store k v => rw [method,Keyed.run,Keyed.insert];cases Keyed.keyFor reg kind k <;> rfl
  | remove k => rw [method,Keyed.run,Keyed.remove];cases Keyed.keyFor reg kind k <;> rfl
  | has => rfl
  | get => rw [method,insist,Keyed.run];cases kind.paired <;> rfl
  | size | clear => rw [method,Keyed.run];cases kind.weak <;> rfl

theorem method_iff : Trace (method reg kind id req) xs out ys ↔
    Keyed.Executes reg kind id xs req ⟨out,ys⟩ := by
  rw [Trace,trace_iff,method_eq,← Keyed.run_iff]
  cases Keyed.run reg kind id xs req with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩
  | some r => cases r;constructor <;> intro eq <;> cases eq <;> rfl

theorem preserves (ok : Trace (method reg kind id req) xs out ys)
    (valid : Keyed.Valid reg kind xs) : Keyed.Valid reg kind ys :=
  (method_iff.mp ok).preserves valid

theorem failed_store {k value : Objects.Value}
    (invalid : Keyed.keyFor reg kind k = none) :
    Trace (method reg kind id (.store k value)) xs .typeError ys ↔ xs = ys := by
  rw [method,invalid,KeyedSchedule.finish,and_iff_right rfl]

theorem missing_remove {k : Objects.Value} (invalid : Keyed.keyFor reg kind k = none) :
    Trace (method reg kind id (.remove k)) xs (.normal (.primitive (.flag false))) xs :=
  method_iff.mpr (.missing invalid)

end JsProof.Test262.KeyedMethods
