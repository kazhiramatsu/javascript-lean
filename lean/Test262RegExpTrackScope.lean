import Test262RegExpTrackBindings
import Test262RegExpTrackCall

/-! Run RegExp.prototype.test assertions in order. Each literal
allocates a new instance in the same realm. A named assertion reads
its previously uninitialized lexical binding after the test. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTrack
open Objects
open Values (Text)
open TopLevel (Env)
open PrimitiveHome (key)
open RegExpTemplate (initial text)
open RegExpCursor (Method)
open RegExpTracks (plain)
open StringScripts (World)
open RegExpMatch (Lookup)

structure Row where
  source : Text
  subject : Text
  localName : Option String
  expected : Bool
  deriving Lean.ToExpr

abbrev Program := List Row

def names : Program → List String
  | [] => []
  | x :: rest => match x.localName with
    | none => names rest
    | some s => s :: names rest

def observe (e : Env) (v : Objects.Value) : Option String → Option Env
  | none => some e
  | some name => e.initialize (key name) v

inductive Observed (strict : Bool) (e : Env) (v : Objects.Value) : Option String → Env → Prop where
  | direct : Observed strict e v none e
  | read : e.read (.script strict) (key name) = none →
      e.initialize (key name) v = some t → t.read (.script strict) (key name) = some v →
      Observed strict e v (some name) t

theorem observed (strict : Bool) (ok : observe e v cell = some t) : Observed strict e v cell t := by
  cases cell with
  | none => cases ok;exact .direct
  | some name =>
    rw [observe] at ok
    have ready := initialized strict ok
    exact .read ready.2.1 ok ready.2.2

def execute : Program → Env → World → Bool
  | [],_,_ => true
  | row :: rows,e,h =>
    match prepare false row.source [] h with
    | none => false
    | some (x,u) =>
      if (Method.test.lookup x.receiver).check u then
        match invoke plain x u row.subject with
        | some (answer,t) =>
          match observe e (.primitive (.flag answer.isSome)) row.localName with
          | none => false
          | some next => decide (answer.isSome = row.expected) && execute rows next t
        | none => false
      else false

inductive Executed (strict : Bool) : Program → Env → World → Prop where
  | nil : Executed strict [] e h
  | cons : Installed false row.source [] h x u →
      (Method.test.lookup x.receiver).Read u → Invoked plain x u row.subject answer t →
      RegExpUnit.test (methods plain x) u (.object x.receiver) (text row.subject) =
        some (.normal answer.isSome,t) →
      Observed strict e (.primitive (.flag answer.isSome)) row.localName next →
      answer.isSome = row.expected → Executed strict rows next t →
      Executed strict (row :: rows) e h

theorem executed (strict : Bool) (ok : execute rows e h = true) :
    Executed strict rows e h := by
  induction rows generalizing e h with
  | nil => exact .nil
  | cons row rows ih =>
    rw [execute] at ok
    split at ok
    next => cases ok
    next x u fresh =>
      split at ok
      next method =>
        split at ok
        next answer t call =>
          split at ok
          next => cases ok
          next next seen =>
            obtain ⟨eq,tail⟩ := Bool.and_eq_true_iff.mp ok
            have yes := invoked plain call
            exact .cons (installed fresh) (Lookup.read method) yes (yes.test plain)
              (observed strict seen) (of_decide_eq_true eq) (ih tail)
        next => cases ok
      next => cases ok

def check (rows : Program) :=
  match start initial false (names rows) with
  | none => false
  | some e => execute rows e initial

def Verified (rows : Program) := ∀ strict, ∃ e, Started initial strict false (names rows) e ∧
  Executed strict rows e initial

theorem verified (ok : check rows = true) : Verified rows := by
  intro strict
  unfold check at ok
  split at ok
  · cases ok
  next e ready => exact ⟨e,started strict ready,executed strict ok⟩

end JsProof.Test262.RegExpTrack
