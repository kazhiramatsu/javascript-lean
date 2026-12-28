import Test262RegExpGroupViewResult
import Test262RegExpGroupViewObserve
import Test262RegExpNameMatchScope

/-! Const bindings and repeated calls on the same RegExp receiver.
No new literal is allocated for the second invocation. Fresh result
arrays and all ordinary reads share one sequence of heaps. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroupView
open Objects
open Values (Text)
open StringScripts (World)
open TopLevel (Env)
open PrimitiveHome (key)
open RegExpTrack (Instance prepare flags Installed installed invoke Invoked invoked
  start Started started initialized)

inductive Statement where
  | literal (name : String) (source : Text) (d : Bool)
  | call (name owner : String) (subject : Text) (qs : List Query)
  deriving Lean.ToExpr

def Statement.binding : Statement → String
  | .literal name .. | .call name .. => name

abbrev Program := List Statement
abbrev Active := Option (Bool × Instance)

def Ready : Active → Prop
  | none => True
  | some (_,x) => RegExpNames.hasNames x.body.names = true

def execute : Program → Active → Env → World → Bool
  | [],_,_,_ => true
  | .literal name s d :: rows,_,e,h =>
    match prepare d s (flags d) h with
    | none => false
    | some (x,u) =>
      match e.initialize (key name) (.object x.receiver) with
      | none => false
      | some next => execute rows (some (d,x)) next u
  | .call .. :: _,none,_,_ => false
  | .call name owner s qs :: rows,some (d,x),e,h =>
    if e.read (.script false) (key owner) = some (.object x.receiver) then
      match invoke (extra d) x h s with
      | some (some i,t) =>
        match e.initialize (key name) (.object i) with
        | some next =>
          match observations i d qs t with
          | some u => execute rows (some (d,x)) next u
          | none => false
        | none => false
      | _ => false
    else false

def Bound (strict : Bool) (e : Env) (name : String) (i : ObjectId) (t : Env) :=
  e.read (.script strict) (key name) = none ∧
    e.initialize (key name) (.object i) = some t ∧
    t.read (.script strict) (key name) = some (.object i)

theorem bound {e : Env} (strict : Bool) (ok : e.initialize (key name) (.object i) = some t) :
    Bound strict e name i t :=
  ⟨(initialized strict ok).2.1,ok,(initialized strict ok).2.2⟩

inductive Executed (strict : Bool) : Program → Active → Env → World → Prop where
  | nil : Executed strict [] active e h
  | literal : Installed d s (flags d) h x u → Bound strict e name x.receiver next →
      Executed strict rows (some (d,x)) next u →
      Executed strict (.literal name s d :: rows) active e h
  | call {x : Instance} : Env.read e (.script strict) (key owner) = some (.object x.receiver) →
      Invoked (extra d) x h s (some i) t →
      (∃ a, RegExpTracks.Selected s x.body (some a) ∧ Captures t i s x.body a d) →
      Bound strict e name i next → AllSeen i d qs t u →
      Executed strict rows (some (d,x)) next u →
      Executed strict (.call name owner s qs :: rows) (some (d,x)) e h

theorem executed (strict : Bool) (ready : Ready active) (ok : execute rows active e h = true) :
    Executed strict rows active e h := by
  induction rows generalizing e h active with
  | nil => exact .nil
  | cons row rows ih =>
    cases row with
    | literal name s d =>
      rw [execute] at ok
      split at ok
      next => cases ok
      next x u made =>
        split at ok
        next => cases ok
        next next cell =>
          have fresh := installed made
          exact .literal fresh (bound strict cell) (ih fresh.parsed.named ok)
    | call name owner s qs =>
      cases active with
      | none => cases ok
      | some pair =>
        obtain ⟨d,x⟩ := pair
        rw [execute] at ok
        split at ok
        next lookup =>
          split at ok
          next i t action =>
            split at ok
            next next cell =>
              split at ok
              next u seen =>
                have done := invoked (extra d) action
                exact .call ((RegExpNameMatch.read_mode _ _ strict).trans lookup)
                  done (delivered ready done) (bound strict cell) (all_seen seen) (ih ready ok)
              next => cases ok
            next => cases ok
          next => cases ok
        next => cases ok

def check (p : Program) :=
  match start initial true (p.map Statement.binding) with
  | none => false
  | some e => execute p none e initial

def Verified (p : Program) :=
  ∀ strict, ∃ e, Started initial strict true (p.map Statement.binding) e ∧
    Executed strict p none e initial

theorem verified (ok : check p = true) : Verified p := by
  intro strict
  unfold check at ok
  split at ok
  · cases ok
  next e begin => exact ⟨e,started strict begin,executed strict trivial ok⟩

end JsProof.Test262.RegExpGroupView
