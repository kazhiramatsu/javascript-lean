import FlowClassCopyGetter
import FlowClassCopyRelation
import FlowClassLinearScope
import Test262CopyOrder

/-! Each spread compiles to a new key snapshot and a separate plan per
    key. Only a normal copy enters the literal's successful transfer log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow (Runs)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

variable {h t : Realm} {i : ObjectId}
open Flow.PropertyTransfer (Handler Handles creating creating_iff compiled)

def source : Handler Locals :=
  Flow.PropertyTransfer.assignment fire Objects.Assign.noBox

theorem handles : Handles methods source :=
  Flow.PropertyTransfer.assignment_iff calls_iff Objects.Assign.noBox

def copy (i : ObjectId) (v : V) : Command Unit :=
  (Flow.PropertyTransfer.compile (creating source) (Objects.Copy.program i v [])).bind fun r =>
    match r.1 with
    | .normal () =>
      .read fun h => .write (record ⟨.normal (),h,r.2⟩) (.done ())
    | _ => .blocked "abrupt object spread"

theorem copy_effect (i v s) : effect (copy i v) s = (copied s i v).map unitAt := by
  rw [copy,sequence,compiled (creating_iff handles),copied,Objects.Copy.run]
  cases (Objects.Copy.program i v []).run (Objects.Copy.operations methods) s with
  | none => rfl
  | some trace => rcases trace with ⟨⟨⟩|_|_,_,_⟩ <;> rfl

def input (x : Input) : Command V :=
  .action (fun h => x.eval h) "unbound object"

def closure (g : Getter) : Command ObjectId :=
  Flow.Linear.emit (fun h => install h g)

def create (i : ObjectId) (k : Text) : Member → Command Unit
  | .data x =>
    (input x).bind fun v => (Flow.PropertyTransfer.create i (.string k) v).bind success
  | .accessor g =>
    (closure g).bind fun id =>
    .read fun s =>
      Flow.Linear.fetch (s.node i) fun o =>
      Flow.Linear.insist (Objects.Copy.canCreate o (.string k))
        (.write (s.setNode i (o.put (.string k) (.accessor (some id) none true true))) (.done ()))

theorem create_effect (i k m s) :
    effect (create i k m) s = (define s i k m).map unitAt := by
  cases m with
  | data x =>
    rw [create,sequence,input,Flow.Linear.action,define]
    cases x.eval s with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,u⟩
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,Flow.PropertyTransfer.create_effect]
      cases Objects.Copy.create u i (.string k) v with
      | none => rfl
      | some out => rcases out with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl
  | accessor g =>
    rw [create,sequence,closure,Flow.Linear.emit_effect,define]
    cases install s g with
    | mk id t =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect,Flow.Linear.lookup]
      cases t.node i with
      | none => rfl
      | some o =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [Flow.Linear.test]
        cases Objects.Copy.canCreate o (.string k) <;> rfl

def entry (i : ObjectId) : Entry → Command Unit
  | .define k m => create i k m
  | .spread x => (input x).bind (copy i)

theorem entry_effect (i e s) :
    effect (entry i e) s = (e.eval i s).map unitAt := by
  cases e with
  | define => exact create_effect ..
  | spread x =>
    rw [entry,sequence,input,Flow.Linear.action,Entry.eval]
    cases x.eval s with
    | none => rfl
    | some result => cases result; exact copy_effect ..

theorem after_iff {op : Command Unit} {result : Option Realm}
    (ok : effect op h = result.map unitAt) :
    Runs machine op h () t ↔ result = some t := by
  rw [runs_iff,ok]
  cases result <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem step_iff {e} : Runs machine (entry i e) h () t ↔ Step i h e t :=
  (after_iff (entry_effect ..)).trans (entry_iff ..)

end JsProof.Test262.CopyScripts.CopyFlow
