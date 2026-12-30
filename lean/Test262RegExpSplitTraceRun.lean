import Test262RegExpSplitTraceRealm

/-! Replay the inherited-setter monitor, species choice, split machine and
JSON serialization before checking any expected value. Assertions in the
callbacks have no effects on a successful route. All their arguments are
retained in events and must pass in the same execution. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpSplitTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace

structure Command where
  data : Input
  expectedFlags : Text
  writes : List (Option Nat)
  jsonText : Text
  log : Text
  deriving Lean.ToExpr, Repr

def expected : List (Option Nat) → Nat → Objects.Value
  | [],_ => .undef
  | some n :: _,0 => num n
  | none :: _,0 => .undef
  | _::xs,i+1 => expected xs i

def agrees (cmd : Command) : Event → Prop
  | .setter i actual => actual = expected cmd.writes i
  | .run subject => subject = cmd.data.target
  | .create p flags => p = original ∧ flags = cmd.expectedFlags
  | .callback _ | .result _ (.symbol _) => False
  | _ => True

def eventOK (cmd : Command) : Event → Bool
  | .setter i actual => decide (actual = expected cmd.writes i)
  | .run subject => decide (subject = cmd.data.target)
  | .create p flags => decide (p = original ∧ flags = cmd.expectedFlags)
  | .callback _ | .result _ (.symbol _) => false
  | _ => true

def eventsOK (cmd : Command) : List Event → Bool
  | [] => true
  | e::es => eventOK cmd e && eventsOK cmd es

theorem callbacks {cmd : Command} {es : List Event} (ok : eventsOK cmd es = true) :
    ∀ e ∈ es, agrees cmd e := by
  induction es with
  | nil => intro e hit; cases hit
  | cons e es ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x hit
    cases hit with
    | tail _ rest => exact ih tail _ rest
    | head =>
      cases e with
      | setter | create | run => unfold agrees; exact of_decide_eq_true head
      | callback => cases head
      | result _ k => cases k with
        | string => trivial
        | symbol => cases head
      | _ => trivial

structure Observation where
  returned : Text
  final : World
  deriving Repr

def action (d : Input) : Option Observation := do
  let h ← beginRow d
  let (.normal (.object id),t) ← split d h | none
  if id = h.nodes.length then
    let (.normal (some s),_) ← encode t id | none
    return ⟨s,t⟩
  else none

def Computed (d : Input) (r : Observation) : Prop :=
  ∃ h u, beginRow d = some h ∧
    RegExpSplit.Applied ops h (.object original) (str d.target) .undef
      (.normal (.object h.nodes.length),r.final) ∧
    JSONSetup.Run (json h.nodes.length) 2 0 r.final (.object h.nodes.length)
      .undef .undef (.normal (some r.returned),u)

theorem computed (ok : action d = some r) : Computed d r := by
  obtain ⟨h,start,body⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨q,t⟩,ran,next⟩ := Assign.bind_some_iff.mp body
  cases q with
  | normal v =>
    cases v with
    | object i =>
      change (if i = h.nodes.length then _ else none) = some r at next
      split at next
      next eq =>
        subst i
        obtain ⟨⟨result,u⟩,printed,last⟩ := Assign.bind_some_iff.mp next
        cases result with
        | normal x =>
          cases x with
          | some text => cases last; exact ⟨h,u,start,RegExpSplit.run_iff.mp ran,encoded printed⟩
          | none => cases last
        | _ => cases last
      · cases next
    | _ => cases next
  | _ => cases next

def logText (s : State) := s.history.reverse.flatMap Event.message

def matchesRow (c : Command) (r : Observation) : Bool :=
  let t := r.final
  eventsOK c t.extra.history &&
    decide (t.extra.hit = false ∧ t.node arrayProto = some monitored ∧
      r.returned = c.jsonText ∧ logText t.extra = c.log)

def accepts (c : Command) := (action c.data).any (matchesRow c)

structure Correct (c : Command) (r : Observation) : Prop where
  execution : Computed c.data r
  inlineChecks : ∀ e ∈ r.final.extra.history, agrees c e
  noSetter : r.final.extra.hit = false
  prototype : r.final.node arrayProto = some monitored
  serialized : r.returned = c.jsonText
  trace : logText r.final.extra = c.log

theorem observed (ok : accepts c = true) : ∃ r, Correct c r := by
  unfold accepts at ok
  cases step : action c.data with
  | none => rw [step] at ok;cases ok
  | some r =>
    rw [step] at ok
    have ⟨events,rest⟩ := Bool.and_eq_true_iff.mp ok
    have ⟨hit,proto,out,log⟩ := of_decide_eq_true rest
    exact ⟨r,computed step,callbacks events,hit,proto,out,log⟩

def all : List Command → Bool
  | [] => true
  | c::cs => accepts c && all cs

inductive Executed : List Command → Prop where
  | done : Executed []
  | more : Correct c r → Executed cs → Executed (c::cs)

theorem executed (ok : all cs = true) : Executed cs := by
  induction cs with
  | nil => exact .done
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,correct⟩ := observed first
    exact .more correct (ih rest)

end JsProof.Test262.RegExpSplitTrace
