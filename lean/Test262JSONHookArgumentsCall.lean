import Test262JSONCallback
import Test262JSONWrapper
import Test262CompoundNumbers

/-! Replay a toJSON body that updates only hidden captured variables.
The surrounding terms cannot refer to those variables. Each call
receives its actual receiver and one text argument. The Number counter
uses ordinary binary64 addition and persists across serializations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONHookArguments
open Objects
open Values (Number Text)
open GeneratorMeta (V)
open JSONCallback (World)
open JSONMethodState (Event)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def body := JSONCallback.Body.give JSONStringValue.undef
def fn := JSONCallback.initial.heap.nodes.length
def ready := (JSONCallback.register JSONCallback.initial body).2
def host := (Reviver.fresh 0).put (.string JSONWrite.field) (.fresh (.object fn))
def target := ready.heap.nodes.length

def initial (name : String) : World :=
  let (i,s) := ready.heap.allocate host
  JSONCallback.bindName {ready with heap := s} name (.object i)

theorem installed (name : String) :
    (initial name).heap.extra.facts.locals = [(name,.object target)] ∧
    (initial name).heap.node target = some host ∧
    JSONCallback.lookup (initial name).table fn = some body ∧
    JSONStringRealm.callable (JSONMethodState.asPlain (initial name).heap) fn = true ∧
    host.own (.string JSONWrite.field) = some (.fresh (.object fn)) := by
  exact ⟨rfl,rfl,rfl,rfl,Object.own_put _ _ _⟩

structure Captures where
  count : Number
  receiver : V
  key : V
  deriving Repr, DecidableEq

def empty : Captures := ⟨Number.ofNat 0,.undef,.undef⟩

def replay : List Event → Option Captures
  | [] => some empty
  | e::es => do
    let c ← replay es
    guard (decide (e.callee = fn))
    let [.primitive (.text key)] := e.args | none
    let n ← Compound.ArithmeticNumber.sum c.count (Number.ofNat 1)
    return ⟨n,e.receiver,.primitive (.text key)⟩

inductive Updates : List Event → Captures → Prop where
  | start : Updates [] empty
  | next : Updates es c → e.callee = fn → e.args = [.primitive (.text key)] →
      Compound.ArithmeticNumber.sum c.count (Number.ofNat 1) = some n →
      Updates (e::es) ⟨n,e.receiver,.primitive (.text key)⟩

theorem updates {es c} (ran : replay es = some c) : Updates es c := by
  induction es generalizing c with
  | nil => cases ran;exact .start
  | cons e es ih =>
    rw [replay] at ran
    obtain ⟨old,prior,ran⟩ := bind_some_iff.mp ran
    obtain ⟨_,guarded,ran⟩ := bind_some_iff.mp ran
    cases args : e.args with
    | nil => rw [args] at ran;cases ran
    | cons arg more =>
      rw [args] at ran
      cases more with
      | cons => cases arg <;> first | cases ran | (rename_i d;cases d <;> cases ran)
      | nil =>
        cases arg with
        | object | symbol => cases ran
        | primitive d =>
          cases d with
          | text key =>
            obtain ⟨n,step,last⟩ := bind_some_iff.mp ran
            cases last
            exact .next (ih prior) (of_decide_eq_true (acceptedGuard guarded)) args step
          | _ => cases ran

end JsProof.Test262.JSONHookArguments
