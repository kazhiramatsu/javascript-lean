import Test262RegExpSeriesCall

/-! Check the replacement completion followed, when requested, by
a cursor or counter observation on the resulting heap. The expected
answer is never used to choose the callback branch. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSeries
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMatch (resolve Resolved resolved)
open RegExpResult (Probe text)
open RegExpProtocol (inspect Observed observed)
open RegExpSubstitution (applyCall Applied applied_iff)
open RegExpExecArguments (read Saw saw)
open RegExpClosures (localVar)

inductive Post where
  | complete
  | count (want : Datum)
  | offset (want : Datum)
  deriving Lean.ToExpr

def observe (c : Context) (h : World) : Post → Bool
  | .complete => true
  | .count want =>
    match localVar h c.name with
    | some (.primitive d) => Harness.same d want
    | _ => false
  | .offset want => read h c.rx RegExpExec.lastKey want

inductive Seen (c : Context) (h : World) : Post → Prop where
  | complete : Seen c h .complete
  | count : localVar h c.name = some (.primitive d) → Harness.same d want = true →
      Seen c h (.count want)
  | offset : Saw h c.rx RegExpExec.lastKey want → Seen c h (.offset want)

theorem seen (ok : observe c h p = true) : Seen c h p := by
  cases p with
  | complete => exact .complete
  | offset => exact .offset (saw ok)
  | count d =>
    rw [observe] at ok
    split at ok
    next _ yes => exact .count yes ok
    next => cases ok

structure Program where
  pattern : RegExpSyntax.Literal
  name : String
  plan : Plan
  probe : Probe
  post : Post
  deriving Lean.ToExpr

def path (c : Context) := RegExpProtocol.Kind.replace.path c.rx

def check (p : Program) : Bool :=
  match setup p.pattern p.name p.plan with
  | none => false
  | some (c,h) => resolve h (path c) &&
    match applyCall (ops c) h (.object c.rx) (text p.probe.subject) (text p.probe.template) with
    | none => false
    | some out =>
      match inspect p.probe.expected out with
      | some t => observe c t p.post
      | none => false

def Verified (p : Program) :=
  ∃ c h out t, Ready p.pattern p.name p.plan c h ∧ Resolved h (path c) ∧
    (∀ s base result, RegExpExec.call (ops c).exec c.rx s (.object c.fn) base = some result →
       Executed c base result) ∧
    Applied (ops c) h (.object c.rx) (text p.probe.subject) (text p.probe.template) out ∧
    Observed p.probe.expected out t ∧ Seen c t p.post

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next c h built =>
    obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
    split at rest
    next => cases rest
    next out run =>
      split at rest
      next t done =>
        exact ⟨c,h,out,t,ready built,resolved found,fun _ _ _ hit => callback hit,
          applied_iff.mp run,observed done,seen rest⟩
      next => cases rest

end JsProof.Test262.RegExpSeries
