import Test262RegExpShadowExec

/-! The receiver is passed to the inherited @@replace and dynamic
RegExpExec still resolves exec after any Array.prototype mutation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpTemplate (text)
open Strings.Protocol (Input getV)

def dispatch (c : Context) (h : World) (fn self : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject,repl] => if fn = .object StringFlags.replace then
      RegExpSubstitution.applyCall c.library h self subject repl
    else none
  | _ => none

def protocol (c : Context) : Strings.Protocol.Ops State :=
  {StringFlags.ops c.rx.scope with strings.conversion.call := dispatch c}

structure Request where
  subject : Text
  replacement : Text
  expected : Text
  deriving Lean.ToExpr

def request (c : Context) (r : Request) : Input :=
  ⟨.replace,text r.subject,.object c.rx.id,text r.replacement⟩

def replace (c : Context) (r : Request) (h : World) : Option World := do
  let u ← StringTrim.locate stringSite h (text r.subject)
  let (.normal (some value),t) ← Strings.Protocol.run .es2025 (protocol c) (request c r) u | none
  if value = text r.expected then some t else none

structure Replaced (c : Context) (r : Request) (h t : World) : Prop where
  string : ∃ u, StringMethodLoan.Resolved stringSite h (text r.subject) u ∧
      Strings.Protocol.Executed .es2025 (protocol c) (request c r) u
        (.normal (some (text r.expected)),t)
  regexp : ∃ before v, getV (protocol c) before (request c r) =
      some (.normal (.object StringFlags.replace),v) ∧
    RegExpSubstitution.Applied c.library v (.object c.rx.id)
      (text r.subject) (text r.replacement) (.normal (text r.expected),t)

theorem replaced (ok : replace c r h = some t) : Replaced c r h t := by
  obtain ⟨u,lookup,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,call,done⟩ := Assign.bind_some_iff.mp next
  split at done
  next value _ =>
    split at done
    next same =>
      cases done
      subst value
      have ran := Strings.Protocol.run_iff.mp call
      obtain ⟨before,fn,v,read,_,_,hit⟩ := ran.returned
      refine ⟨⟨u,StringTrim.located lookup,ran⟩,before,v,?_⟩
      change dispatch c v fn (.object c.rx.id) [text r.subject,text r.replacement] = _ at hit
      rw [dispatch] at hit
      split at hit
      next eq => subst fn;exact ⟨read,RegExpSubstitution.applied_iff.mp hit⟩
      next => cases hit
    next => cases done
  next => cases done

end JsProof.Test262.RegExpShadow
