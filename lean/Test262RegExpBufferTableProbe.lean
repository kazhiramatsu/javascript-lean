import Test262RegExpBufferTableExpressions

/-! A fresh literal or constructor use in a Boolean or SameValue
assertion. The expected field is evaluated independently of the search.
A successful probe yields a receiver allocation and an execution in
that same world, with the proper inherited method resolution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpBufferTable
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (Built Called Observation verify recognize holder)

open RegExpBufferCall (recognized called Created Pristine initial Frame Observed)
open RegExpCursor (Method)
open RegExpTemplate (path text)
open RegExpMatch (Resolved)
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)

structure Query where
  literal : Bool
  source : Words
  flags : Text
  input : Words
  want : Want
  message : Words
  deriving Repr, DecidableEq, Lean.ToExpr

def good (a : Anchor) (e : Env) (q : Query) := Id.run do
  let some source := join e q.source | return false
  let some p := recognize source q.flags | return false
  let some subject := join e q.input | return false
  let some expected := q.want.read e | return false
  let some _ := join e q.message | return false
  return decide (p.body.first = some a) && (verify p subject 0 expected).isSome

def Passed (a : Anchor) (e : Env) (q : Query) :=
  ∃ source p subject expected msg n,
    Assembled e q.source source ∧ Built source q.flags p ∧
    p.body.first = some a ∧ Assembled e q.input subject ∧
    q.want.read e = some expected ∧ Assembled e q.message msg ∧
    Called p subject 0 expected n

theorem passed {a e q} (ok : good a e q = true) : Passed a e q := by
  unfold good at ok
  dsimp only [Id.run] at ok
  split at ok
  next source read =>
    split at ok
    next p rx =>
      split at ok
      next subject input =>
        split at ok
        next expected want =>
          split at ok
          next msg message =>
            obtain ⟨family,same⟩ := Bool.and_eq_true_iff.mp ok
            cases hit : verify p subject 0 expected with
            | none => rw [hit] at same;cases same
            | some n => exact ⟨source,p,subject,expected,msg,n,assembled read,recognized rx,
                of_decide_eq_true family,assembled input,want,assembled message,called hit⟩
          next => cases ok
        next => cases ok
      next => cases ok
    next => cases ok
  next => cases ok

theorem replay {s f p subject expected n} (made : Built s f p)
    (checked : Called p subject 0 expected n) (literal : Bool) :
    let h := RegExpTemplate.initial
    let i := h.nodes.length
    let u := (h.allocate (holder 0)).2
    Resolved h (path literal) ∧ Created h s f p i u ∧
    (Method.test.lookup i).Read u ∧ (Method.exec.lookup i).Read u ∧
    ∃ a t, exec ops (RegExpBufferCall.slots i p) u (.object i) (text subject) =
        some (.normal a,t) ∧
      RegExpUnit.test (dispatch ops (RegExpBufferCall.slots i p) builtinExec) u (.object i)
        (text subject) = some (.normal a.isSome,t) ∧
      t.node i = some (holder n) ∧ Frame u i t ∧ Observed t a expected := by
  obtain ⟨refs,start⟩ := RegExpBufferCall.primitive made literal
  exact ⟨refs,start,RegExpBufferCall.invoked checked start.object RegExpBufferCall.fresh_proto.1⟩

end JsProof.Test262.RegExpBufferTable
