import Test262RegExpHintInit

/-! The assertion checks both the entire replacement and the value
left in the closed-over binding. The input object may supply a match,
a capture, length or position. These use different preferred hints. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpHint
open Objects
open RegExpProtocol (inspect Observed observed)
open RegExpCallback (Context install path)
open RegExpSubstitution (applyCall Applied applied_iff)
open RegExpMatch (resolve Resolved resolved)
open RegExpGroups (equal Same same)
open RegExpClosures (localVar)
open RegExpResult (text)

def ops (p : Program) (c : Context) := install c.prior c.fn (hook p.out)

def check (p : Program) : Bool :=
  match setup p with
  | none => false
  | some (c,h) =>
    resolve h (path c) &&
      match applyCall (ops p c) h (.object c.rx) (text p.probe.subject) (text p.probe.template) with
      | none => false
      | some out =>
        match inspect p.probe.expected out with
        | none => false
        | some t => equal (localVar t p.out) (some (.primitive p.want))

def Verified (p : Program) :=
  ∃ c h out t, Ready p c h ∧ Resolved h (path c) ∧
    Applied (ops p c) h (.object c.rx) (text p.probe.subject) (text p.probe.template) out ∧
    Observed p.probe.expected out t ∧ Same (localVar t p.out) (some (.primitive p.want))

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
      next => cases rest
      next t done =>
        exact ⟨c,h,out,t,ready built,resolved found,applied_iff.mp run,observed done,same rest⟩

end JsProof.Test262.RegExpHint
