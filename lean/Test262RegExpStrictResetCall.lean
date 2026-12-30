import Test262RegExpStrictResetRealm

/-! Evidence for each step before the denied Set. A missing
String method, throwing accessor, wrong flags or a failed property
definition cannot discharge the TypeError assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpStrictReset
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open Objects.RegExpReset (Readable Barrier)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open Objects.RegExpReset (Gate)
open Strings.Protocol (getV Executed)
open RegExpFlags (access)

def fetch (x : Frame) (s : Text) (m : Method) (h : World) : Option World :=
  match getV (protocol x) h (m.request s x.id) with
  | some (.normal (.object f),t) => if m.hook = f then some t else none
  | _ => none

def FoundHook (x : Frame) (s : Text) (m : Method) (h t : World) :=
  getV (protocol x) h (m.request s x.id) = some (.normal (.object m.hook),t)

theorem fetched (ok : fetch x s m h = some t) : FoundHook x s m h t := by
  unfold fetch at ok
  split at ok
  next f u step =>
    split at ok
    next same =>
      subst f
      cases ok
      exact step
    next => cases ok
  next => cases ok

def inspect (x : Frame) (h : World) (v : Objects.Value) : Option World :=
  match access (library x).exec.getter (library x).flagsGetter (library x).exec.fuel h x.id
      Strings.Protocol.flags with
  | some (.normal (.primitive (.text [103])),t) => do
    let o ← t.node x.id
    if o.own lastKey = some (.data v false false false) then some t else none
  | _ => none

theorem inspected (ok : inspect x h v = some t) : Gate (library x) h x.id [103] t v := by
  unfold inspect at ok
  split at ok
  next u step =>
    obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next fixed =>
      cases rest
      exact ⟨RegExpFlags.access_iff.mp step,RegExpReset.text rfl _ _,rfl,Nat.zero_lt_succ _,
        ⟨o,false,false,node,fixed⟩⟩
    next => cases rest
  next => cases ok

theorem failed {x : Frame} {s : Text} {m : Method} (valid : Strings.allowed s = true)
    (extra : m.valid = true) (found : FoundHook x s m h u)
    (ready : Gate (library x) u x.id [103] t v) :
    Executed .es2025 (protocol x) (m.request s x.id) h (.typeError,t) := by
  have arg := RegExpReset.text valid (library x) u
  cases m with
  | matching =>
    have bad := Objects.RegExpMatches.run_iff.mpr (RegExpReset.matching arg ready)
    exact .normal found (.called (out := (.typeError,t)) rfl rfl bad)
  | replace r =>
    have prep : RegExpReplace.Prepared (library x) u (text r) (.normal (.template r),u) :=
      Outcome.Follows.normal (RegExpReset.text extra (library x) u) rfl
    have bad := RegExpSubstitution.applied_iff.mpr
      (RegExpReset.replacing arg ready prep _)
    exact .normal found (.called (out := (.typeError,t)) rfl rfl bad)

def invoke (x : Frame) (s : Text) (m : Method) (h : World) (v : Objects.Value) : Option World := do
  if Strings.allowed s && m.valid && kind.check h then
    let u ← StringTrim.locate m.site h (text s)
    let w ← fetch x s m u
    inspect x w v
  else none

structure Called (x : Frame) (s : Text) (m : Method) (h : World) (v : Objects.Value)
    (t : World) : Prop where
  type : kind.Read h
  call : ∃ u w, StringMethodLoan.Resolved m.site h (text s) u ∧ FoundHook x s m u w ∧
    Gate (library x) w x.id [103] t v ∧
    Executed .es2025 (protocol x) (m.request s x.id) u (.typeError,t)
  preserved : Barrier t x.id v

theorem called (ok : invoke x s m h v = some t) : Called x s m h v t := by
  unfold invoke at ok
  split at ok
  next good =>
    obtain ⟨both,error⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨subject,repl⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨u,method,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨w,get,done⟩ := Assign.bind_some_iff.mp more
    have gate := inspected done
    exact ⟨RegExpMatch.Lookup.read error,⟨u,w,StringTrim.located method,fetched get,gate,
      failed subject repl (fetched get) gate⟩,gate.fixed⟩
  next => cases ok

end JsProof.Test262.RegExpStrictReset
