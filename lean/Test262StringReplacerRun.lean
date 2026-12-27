import Test262StringReplacerBody
import ObjectStringDispatchInvalid
import ObjectStringDispatchReturn
import ObjectStringMatchAllNull

/-! Discharge the flag gate and fetch the callable before any fallback
conversion. Separate probes show that converting the pattern or a
monitored receiver at this point would throw. Probes do not modify the
actual execution state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringReplacer
open Objects
open Values (Datum Text)
open StringScripts (World)
open Strings.Protocol (getV)

structure Program where
  setup : Setup
  body : Body
  expected : Datum
  calls : Nat
  poisoned : Option Nat
  deriving Repr, Lean.ToExpr

def preflight (x : Context) (b : Body) : Option World := do
  let model := ops x b
  let (.normal true,t) ← model.strings.isRegExp x.frame.heap (.object x.pattern) | none
  let (.normal (.primitive (.text flags)),u) ←
    model.strings.conversion.get t x.pattern Strings.Protocol.flags | none
  let (.normal (.object fn),h) ← getV model u x.request | none
  if Strings.allowed flags && flags.contains 103 && decide (fn = x.function)
    then return h else none

structure Ready (x : Context) (b : Body) (h : World) : Prop where
  steps : ∃ t u flags,
    (ops x b).strings.isRegExp x.frame.heap (.object x.pattern) = some (.normal true,t) ∧
    (ops x b).strings.conversion.get t x.pattern Strings.Protocol.flags =
      some (.normal (.primitive (.text flags)),u) ∧
    Strings.allowed flags = true ∧ flags.contains 103 = true ∧
    getV (ops x b) u x.request = some (.normal (.object x.function),h)

theorem ready (ok : preflight x b = some h) : Ready x b h := by
  rw [preflight] at ok
  dsimp only at ok
  obtain ⟨_,tested,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next t =>
    obtain ⟨_,read,tail⟩ := Assign.bind_some_iff.mp rest
    split at tail
    next codes u =>
      obtain ⟨_,method,finish⟩ := Assign.bind_some_iff.mp tail
      split at finish
      next fn t' =>
        split at finish
        next good =>
          cases finish
          rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
          obtain ⟨⟨valid,global⟩,rfl⟩ := good
          exact ⟨t,u,codes,tested,read,valid,global,method⟩
        next => cases finish
      next => cases finish
    next => cases tail
  next => cases rest

theorem executes (start : Ready x b h) (ok : expect x b) (ed : Strings.Protocol.Edition) :
    Strings.Protocol.Executed ed (ops x b) x.request x.frame.heap
      (.normal (some (.primitive b.result)),x.finish h) := by
  obtain ⟨_,_,_,pattern,read,valid,global,method⟩ := start.steps
  apply Strings.Protocol.run_iff.mp
  rw [Strings.Protocol.fetched_after_flags (i := x.pattern) rfl rfl rfl pattern read
    (Strings.MatchCreation.primitive valid ..) global]
  have callable : (ops x b).strings.conversion.callable h (.object x.function) = true :=
    (Bool.or_eq_true ..).mpr (.inl (decide_eq_true rfl))
  exact Strings.Protocol.fetch_iff.mpr (.normal method (.called (out :=
    (.normal (.primitive b.result),x.finish h)) rfl callable (called ok h).reached))

def wouldThrow (x : Context) (b : Body) (h : World) (i : ObjectId) (why : Text) (n : Nat) :=
  match Strings.toText (ops x b).strings h (.object i) with
  | some (.throwValue (.primitive (.text message)),u) =>
    decide (message = why ∧ u.extra.count "poisoned" = n)
  | _ => false

def WouldThrow (x : Context) (b : Body) (h : World) (i : ObjectId) (why : Text) (n : Nat) :=
  ∃ t, Strings.Coerced (ops x b).strings h (.object i) .string
    StringScripts.codec.asText (.throwValue (.primitive (.text why)),t) ∧
    t.extra.count "poisoned" = n

theorem probed (ok : wouldThrow x b h i why n = true) : WouldThrow x b h i why n := by
  rw [wouldThrow] at ok
  split at ok
  next _ t hit =>
    obtain ⟨rfl,count⟩ := of_decide_eq_true ok
    exact ⟨t,Strings.coerce_iff.mp hit,count⟩
  next => cases ok

def checkMode (p : Program) (x : Context) (h : World) :=
  match p.setup.mode,p.poisoned with
  | .shared reason,some n => wouldThrow x p.body h x.args.receiver reason 1 && decide (n = 0)
  | .separate _,none => true
  | _,_ => false

def checkBody (p : Program) (x : Context) (h : World) :=
  wouldThrow x p.body h x.pattern p.setup.reason 0 && checkMode p x h &&
  decide (expect x p.body ∧ h.extra.count "called" = 0 ∧ h.extra.count "poisoned" = 0 ∧
    (x.finish h).extra.count "called" = p.calls ∧ p.body.result = p.expected)

def check (p : Program) :=
  match prepare p.setup with
  | none => false
  | some x =>
    match preflight x p.body with
    | none => false
    | some h => checkBody p x h

structure Success (p : Program) (x : Context) (h : World) : Prop where
  dispatch : ∀ ed, Strings.Protocol.Executed ed (ops x p.body) x.request x.frame.heap
    (.normal (some (.primitive p.expected)),x.finish h)
  returned : Strings.Protocol.Returned (ops x p.body) x.request (.primitive p.expected) (x.finish h)
  applied : Called x p.body h (x.finish h)
  pattern : WouldThrow x p.body h x.pattern p.setup.reason 0
  shared : ∀ reason, p.setup.mode = .shared reason →
    WouldThrow x p.body h x.args.receiver reason 1 ∧ p.poisoned = some 0
  calls : (x.finish h).extra.count "called" = p.calls ∧ p.calls = 1
  quiet : (x.finish h).extra.count "poisoned" = 0

theorem success (start : Ready x p.body h) (ok : checkBody p x h = true) : Success p x h := by
  rw [checkBody,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨guarded,mode⟩,agree,zero,quiet,uses,result⟩ := ok
  have call := called agree h
  have dispatch := executes start agree
  rw [result] at dispatch
  refine ⟨dispatch,(dispatch .es2025).returned,call,probed guarded,?_,
    ⟨uses,by rw [← uses,call.counted,zero]⟩,?_⟩
  · intro reason eq
    rw [checkMode,eq] at mode
    cases counter : p.poisoned with
    | none => rw [counter] at mode; cases mode
    | some n =>
      rw [counter,Bool.and_eq_true,decide_eq_true_eq] at mode
      exact ⟨probed mode.1,congrArg some mode.2⟩
  · exact quiet

def Verified (p : Program) :=
  StringEdition.Listed .replaceAll ∧ ∃ x h, Prepared p.setup x ∧ Ready x p.body h ∧ Success p x h

theorem verified (ok : check p = true) : Verified p := by
  rw [check] at ok
  split at ok
  next => cases ok
  next x start =>
    split at ok
    next => cases ok
    next h run =>
      exact ⟨StringEdition.listed _,x,h,prepared start,ready run,success (ready run) ok⟩

end JsProof.Test262.StringReplacer
