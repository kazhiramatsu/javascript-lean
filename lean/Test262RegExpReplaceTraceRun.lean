import Test262RegExpReplaceTraceRealm
import Test262RegExpSplitTraceRun

/-! Expected callback replies are checked only on the completed history.
The replacement template or function body runs on the match objects
returned by the preceding scan, including out-of-order indices. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpReplaceTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace
open RegExpSplitTrace (expected logText)

structure Wanted where
  arity : Nat
  matched : Text
  first : Text
  second : Text
  position : Nat
  deriving Lean.ToExpr, Repr

def Wanted.args (w : Wanted) (s : Text) :=
  [num w.arity,str w.matched,str w.first,str w.second,num w.position,str s]

structure Command where
  data : Input
  replacer : Replacer
  callback : Option Wanted
  writes : List (Option Nat)
  returned : Text
  log : Text
  deriving Lean.ToExpr, Repr

def claim (c : Command) := c.callback.map (·.args c.data.target)

def agrees (cmd : Command) : Event → Prop
  | .setter i actual => actual = expected cmd.writes i
  | .run subject => subject = cmd.data.target
  | .callback args => claim cmd = some args
  | .create .. | .result _ (.symbol _) => False
  | _ => True

def eventOK (cmd : Command) : Event → Bool
  | .setter i actual => decide (actual = expected cmd.writes i)
  | .run subject => decide (subject = cmd.data.target)
  | .callback args => decide (claim cmd = some args)
  | .create .. | .result _ (.symbol _) => false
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
      | setter | callback | run => unfold agrees; exact of_decide_eq_true head
      | create => cases head
      | result _ k => cases k with
        | string => trivial
        | symbol => cases head
      | _ => trivial

structure Observation where
  returned : Text
  final : World
  deriving Repr


def action (d : Input) (r : Replacer) : Option Observation := do
  let h ← setup d receiver
  let (.normal (.primitive (.text s)),t) ← apply d r h | none
  return ⟨s,t⟩

def Computed (d : Input) (r : Replacer) (o : Observation) : Prop :=
  ∃ h, setup d receiver = some h ∧ Replaced d r h o.returned o.final

theorem computed (ok : action d r = some o) : Computed d r o := by
  obtain ⟨h,start,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨out,t⟩,ran,ending⟩ := Assign.bind_some_iff.mp rest
  cases out with
  | normal v =>
    cases v with
    | primitive p =>
      cases p with
      | text s => cases ending; exact ⟨h,start,replace_iff.mp ran⟩
      | _ => cases ending
    | _ => cases ending
  | _ => cases ending

def matchesRow (c : Command) (r : Observation) : Bool :=
  let t := r.final
  eventsOK c t.extra.history &&
    decide (t.extra.hit = false ∧ t.node arrayProto = some monitored ∧
      r.returned = c.returned ∧ logText t.extra = c.log)

def accepts (c : Command) := (action c.data c.replacer).any (matchesRow c)

structure Correct (c : Command) (r : Observation) : Prop where
  execution : Computed c.data c.replacer r
  inlineChecks : ∀ e ∈ r.final.extra.history, agrees c e
  noSetter : r.final.extra.hit = false
  prototype : r.final.node arrayProto = some monitored
  output : r.returned = c.returned
  trace : logText r.final.extra = c.log

theorem observed (ok : accepts c = true) : ∃ r, Correct c r := by
  unfold accepts at ok
  cases step : action c.data c.replacer with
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

end JsProof.Test262.RegExpReplaceTrace
