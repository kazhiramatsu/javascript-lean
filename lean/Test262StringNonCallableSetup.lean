import Test262StringFlags

/-! A helper invocation creates a fresh RegExp and installs an own
symbol getter. The captured argument is visible only once the global
flag gate has succeeded. The local getter count starts at zero. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11000

namespace JsProof.Test262.StringNonCallable
open Objects
open Values (Text)
open StringScripts (World)
open StringFlags (initial)
open Strings.Protocol (Method)

structure Body where
  rx : StringFlags.Literal
  method : Method
  subject : Text
  count : Nat
  deriving Repr, Lean.ToExpr

def Body.key (b : Body) := StringHook.property b.method
def Body.input (b : Body) (i : ObjectId) : Strings.Protocol.Input :=
  ⟨b.method,.primitive (.text b.subject),.object i,.undef⟩

structure Frame where
  id : ObjectId
  installed : StringFlags.Realm
  tested : World
  flags : Text
  ready : World
  fn : ObjectId

def active (scope : StringFlags.Scope) (id : ObjectId) : Bool :=
  match scope.callbacks.find? (fun pair => pair.1 == id) with
  | some (_,.captured) => true
  | _ => false

def prepare (b : Body) : Option Frame := do
  let (i,r) := StringFlags.create initial b.rx.codes
  let t ← StringFlags.define r i b.key (.getter .captured)
  let (.normal true,u) ← StringFlags.isRegExp t.scope t.heap (.object i) | none
  let (.normal (.primitive (.text s)),h) ← StringFlags.read t.scope u i Strings.Protocol.flags | none
  let o ← h.node i
  let some (.accessor (some fn) none false false) := o.own b.key | none
  if Strings.allowed s && s.contains 103 && active t.scope fn &&
      decide (h.extra.count "called" = 0) then return ⟨i,t,u,s,h,fn⟩ else none

structure Prepared (b : Body) (x : Frame) : Prop where
  fresh : ∃ r, StringFlags.Allocated initial b.rx x.id r ∧
    StringFlags.Defined r x.id b.key (.getter .captured) x.installed
  pattern : StringFlags.isRegExp x.installed.scope x.installed.heap (.object x.id) =
    some (.normal true,x.tested)
  flags : StringFlags.read x.installed.scope x.tested x.id Strings.Protocol.flags =
    some (.normal (.primitive (.text x.flags)),x.ready)
  property : ∃ o, x.ready.node x.id = some o ∧
    o.own b.key = some (.accessor (some x.fn) none false false)
  string : Strings.allowed x.flags = true
  global : x.flags.contains 103 = true
  callback : active x.installed.scope x.fn = true
  initialCount : x.ready.extra.count "called" = 0

theorem prepared (ok : prepare b = some x) : Prepared b x := by
  rw [prepare] at ok
  dsimp only at ok
  obtain ⟨t,defined,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,tested,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next u =>
    obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next s h =>
      obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next fn hit =>
        split at rest
        next yes =>
          cases rest
          rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
          exact ⟨⟨_,StringFlags.allocated initial b.rx,StringFlags.defined defined⟩,tested,read,
            ⟨o,node,hit⟩,yes.1.1.1,yes.1.1.2,yes.1.2,yes.2⟩
        next => cases rest
      next => cases rest
    next => cases rest
  next => cases rest

end JsProof.Test262.StringNonCallable
