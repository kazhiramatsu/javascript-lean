import Test262RegExpBufferStartUpdate
import Test262RegExpTemplateCall

/-! String.prototype.replace uses GetMethod and the intrinsic
@@replace protocol. A global call collects results through the same
Unicode search and lastIndex commit as each standalone test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpBufferStart
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (holder index Pristine Frame Created Built recognized recognize)
open StringScripts (World State)
open RegExpSteps (ops)
open RegExpCursor (Method)
open RegExpTemplate (path text initial site)
open StringFlags (prototype)
open StringMatchIterator (builtinExec)

open Objects.Strings.Protocol (Input getV)

structure Active where
  id : ObjectId
  flags : Text
  rule : Rule

def Active.scope (x : Active) : StringFlags.Scope := {slots := [(x.id,x.flags)]}

def native (x : Active) : RegExpUnit.Ops State :=
  {ops with getter := StringFlags.getter x.scope}

def library (x : Active) : Objects.RegExpMatches.Ops State where
  exec := RegExpBuffer.dispatch (native x) (RegExpBufferCall.slots x.id x.rule) builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget := fun s => s.length + 2

theorem intrinsic {x : Active}
    (found : RegExpExec.Read (library x).exec h x.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.run (library x).exec h x.id s = some out ↔
      Executed .ecma2025 (native x) x.rule t x.id s out := by
  have branded : RegExpBufferCall.slots x.id x.rule x.id = some x.rule := by
    rw [RegExpBufferCall.slots,ite_eq_left rfl]
  dsimp only [library]
  rw [RegExpBuffer.dynamic (ops := native x) (fn := builtinExec) found branded]
  exact run_iff

def relay (x : Active) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject,r] => if fn = .object StringFlags.replace then
      RegExpSubstitution.applyCall (library x) h receiver subject r
    else none
  | _ => none

def protocol (x : Active) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := relay x}

structure Replace where
  rx : Pattern
  subject : Text
  template : Text
  expected : Text
  message : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def request (a : Replace) (x : Active) : Input :=
  ⟨.replace,text a.subject,.object x.id,text a.template⟩

def invoke (a : Replace) (x : Active) (h : World) : Option (Text × World) := do
  let u ← StringTrim.locate (site false) h (text a.subject)
  let (.normal (some (.primitive (.text result))),t) ←
    Strings.Protocol.run .es2025 (protocol x) (request a x) u | none
  return (result,t)

structure Called (a : Replace) (x : Active) (h : World) (result : Text) (t : World) : Prop where
  string : ∃ u, StringMethodLoan.Resolved (site false) h (text a.subject) u ∧
    Strings.Protocol.Executed .es2025 (protocol x) (request a x) u
      (.normal (some (text result)),t)
  regexp : ∃ before v, getV (protocol x) before (request a x) =
      some (.normal (.object StringFlags.replace),v) ∧
    RegExpSubstitution.Applied (library x) v (.object x.id)
      (text a.subject) (text a.template) (.normal (text result),t)

theorem called {a : Replace} {x : Active} (ok : invoke a x h = some (s,t)) :
    Called a x h s t := by
  obtain ⟨u,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,sent,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next =>
    cases last
    have ran := Strings.Protocol.run_iff.mp sent
    obtain ⟨before,fn,v,read,_,_,hit⟩ := ran.returned
    refine ⟨⟨u,StringTrim.located found,ran⟩,before,v,?_⟩
    change relay x v fn (.object x.id) [text a.subject,text a.template] = _ at hit
    rw [relay] at hit
    split at hit
    next same => subst fn;exact ⟨read,RegExpSubstitution.applied_iff.mp hit⟩
    next => cases hit
  next => cases last

def active (a : Replace) (p : Rule) : Active := ⟨initial.nodes.length,a.rx.flags,p⟩

def replace (a : Replace) := Id.run do
  let some p := a.rx.decode | return false
  let some (s,_) := invoke a (active a p) (initial.allocate (holder 0)).2 | return false
  return decide (s = a.expected ∧ a.message.length ≤ 9007199254740991)

def Replaced (a : Replace) :=
  ∃ p t, Ready a.rx p ∧ RegExpMatch.Resolved initial (path true) ∧
    Created initial a.rx.source a.rx.flags p initial.nodes.length (initial.allocate (holder 0)).2 ∧
    Called a (active a p) (initial.allocate (holder 0)).2 a.expected t ∧
    a.message.length ≤ 9007199254740991

theorem replaced {a} (ok : replace a = true) : Replaced a := by
  unfold replace at ok
  dsimp only [Id.run] at ok
  split at ok
  next p compiled =>
    split at ok
    next s t found =>
      obtain ⟨same,size⟩ := of_decide_eq_true ok
      subst s
      have known := ready compiled
      obtain ⟨lookup,made⟩ := RegExpBufferCall.primitive known.1 true
      exact ⟨p,t,known,lookup,made,called found,size⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpBufferStart
