import Test262StringMatchGroupsBridge

/-! Reuse the declaration environment and observations of explicit
exec. Each new call performs method lookup and dynamic dispatch on
the active literal. A TDZ or name mismatch invalidates the script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringMatchGroups
open Objects
open Values (Text)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpTrack (Instance flags)
open RegExpGroupView (extra)
open StringMatchIterator (builtinExec)
open Strings.Composition (text)

open TopLevel (Env)
open RegExpGroupView (Statement Active Ready Bound bound observations AllSeen all_seen
  delivered Captures)
open RegExpTrack (prepare Installed installed start Started started)

abbrev Program := RegExpGroupView.Program

def invoke (d : Bool) (x : Instance) (h : World) (s : Text) := do
  let (_,u) ← dispatch d x h s
  RegExpTrack.invoke (extra d) x u s

def Invoked (d : Bool) (x : Instance) (h : World) (s : Text) (i : ObjectId) (t : World) :=
  ∃ a u, Route d x h s a u ∧ RegExpTrack.Invoked (extra d) x u s (some i) t ∧
    Objects.RegExpMatches.Executed (ops d x) a (.object x.receiver) (text s)
      (.normal (.object i),t)

theorem invoked (ok : invoke d x h s = some (some i,t)) : Invoked d x h s i t := by
  obtain ⟨⟨a,u⟩,route,call⟩ := Assign.bind_some_iff.mp ok
  have done := RegExpTrack.invoked _ call
  exact ⟨a,u,dispatched route,done,matched (dispatched route) done⟩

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
      match invoke d x h s with
      | some (some i,t) =>
        match e.initialize (key name) (.object i) with
        | some next =>
          match observations i d qs t with
          | some u => execute rows (some (d,x)) next u
          | none => false
        | none => false
      | _ => false
    else false

inductive Executed (strict : Bool) : Program → Active → Env → World → Prop where
  | nil : Executed strict [] active e h
  | literal : Installed d s (flags d) h x u → Bound strict e name x.receiver next →
      Executed strict rows (some (d,x)) next u →
      Executed strict (.literal name s d :: rows) active e h
  | call {x : Instance} : Env.read e (.script strict) (key owner) = some (.object x.receiver) →
      Invoked d x h s i t →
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
                have done := invoked action
                obtain ⟨_,_,_,raw,_⟩ := invoked action
                exact .call ((RegExpNameMatch.read_mode _ _ strict).trans lookup)
                  done (delivered ready raw) (bound strict cell) (all_seen seen) (ih ready ok)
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

end JsProof.Test262.StringMatchGroups
