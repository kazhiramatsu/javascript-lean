import Test262RegExpArrowDispatch

/-! Evaluate the String method before allocating the arrow. A fresh
function identity is callable only through its activation on the
current heap. The String and RegExp dispatches are both witnessed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow
open Objects
open Values (Text)
open StringScripts (State World proto)
open RegExpTemplate (Frame text)
open Strings.Protocol (Input getV)

def dispatch (c : Site) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject,repl] => if fn = .object StringFlags.replace then
      RegExpSubstitution.applyCall c.ops h receiver subject repl
    else none
  | _ => none

def protocol (c : Site) : Strings.Protocol.Ops State :=
  {StringFlags.ops c.frame.scope with strings.conversion.call := dispatch c}

def request (c : Site) (s : Text) : Input :=
  ⟨.replace,text s,.object c.frame.id,.object c.fn⟩

def replace (c : Site) (s : Text) :=
  Strings.Protocol.run .es2025 (protocol c) (request c s)

structure Replaced (c : Site) (s : Text) (h : World) (result : Text) (t : World) : Prop where
  string : Strings.Protocol.Executed .es2025 (protocol c) (request c s) h
    (.normal (some (text result)),t)
  regexp : ∃ before v, getV (protocol c) before (request c s) =
      some (.normal (.object StringFlags.replace),v) ∧
    RegExpSubstitution.Applied c.ops v (.object c.frame.id)
      (text s) (.object c.fn) (.normal (text result),t) ∧ Observed c s v result t

theorem replaced (input : Strings.allowed s = true)
    (ok : replace c s h = some (.normal (some (text result)),t)) :
    Replaced c s h result t := by
  have ran := Strings.Protocol.run_iff.mp ok
  obtain ⟨before,fn,v,read,_,_,hit⟩ := ran.returned
  refine ⟨ran,before,v,?_⟩
  change dispatch c v fn (.object c.frame.id) [text s,.object c.fn] = _ at hit
  rw [dispatch] at hit
  split at hit
  next same =>
    subst fn
    have invoked := RegExpSubstitution.applied_iff.mp hit
    exact ⟨read,invoked,observed input invoked⟩
  next => cases hit

structure Case where
  input : Text
  arrow : Arrow
  expected : Text
  deriving Lean.ToExpr

def closure := proto RegExpIterator.functionPrototype

def checkCase (name : String) (a : Case) (x : Frame) (h : World) : Option World := do
  let u ← StringTrim.locate (RegExpTemplate.site false) h (text a.input)
  let (fn,w) := u.allocate closure
  let (.normal (some (.primitive (.text s))),t) ← replace ⟨x,fn,name,a.arrow⟩ a.input w | none
  if Strings.allowed a.input && decide (s = a.expected) then some t else none

def Checked (name : String) (a : Case) (x : Frame) (h t : World) :=
  ∃ u fn w, StringMethodLoan.Resolved (RegExpTemplate.site false) h (text a.input) u ∧
    u.allocate closure = (fn,w) ∧ u.node fn = none ∧ w.node fn = some closure ∧
    Replaced ⟨x,fn,name,a.arrow⟩ a.input w a.expected t

theorem checked (ok : checkCase name a x h = some t) : Checked name a x h t := by
  obtain ⟨u,lookup,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,call,done⟩ := Assign.bind_some_iff.mp next
  split at done
  next =>
    split at done
    next same =>
      cases done
      obtain ⟨valid,eq⟩ := Bool.and_eq_true_iff.mp same
      cases of_decide_eq_true eq
      exact ⟨u,_,_,StringTrim.located lookup,rfl,u.allocate_fresh closure,u.node_allocate closure,
        replaced valid call⟩
    next => cases done
  next => cases done

end JsProof.Test262.RegExpArrow
