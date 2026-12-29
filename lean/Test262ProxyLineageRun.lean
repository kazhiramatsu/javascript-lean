import Test262ProxyLineageWalk

/-! Fresh receiver, ordinary target and a getPrototypeOf override.
The callback resolves the formal before reading a global, even when
the formal shadows the receiver. Only [[GetPrototypeOf]] is needed
from the helper's handler. Successful checks include the exact call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyLineage
open Objects ProxyPrototype
open GeneratorMeta (flag unpack)

structure Program where
  receiver : String
  array : Bool
  handler : String
  parameter : String
  result : Option String
  proxy : String
  expected : Bool
  deriving Repr, Lean.ToExpr

def body (p : Program) : Callback :=
  let leaf := match p.result with
    | some x => Leaf.varRef x
    | none => Leaf.value (.primitive .null)
  ⟨[p.parameter],[],.normal (.simple (.atom leaf))⟩

structure Prepared where
  world : World
  receiver : ObjectId
  proxy : ObjectId
  link : Link

def prepare (p : Program) : Option Prepared := do
  let s ← World.reserve {} [p.receiver,p.handler,p.proxy]
  let (obj,s) := if p.array then s.emptyArray else s.object ProxyCall.dataObject
  let s ← s.assign p.receiver obj
  let (handler,s) := s.register [(.get,.method (body p))]
  let s ← s.assign p.handler (.object handler)
  let (target,s) := s.fresh ProxyCall.dataObject
  let (proxy,s) ← s.wrap (.object target) (.existing p.handler)
  let s ← s.assign p.proxy proxy
  return ⟨s,← s.idOf [] p.receiver,← s.idOf [] p.proxy,⟨target,handler⟩⟩

def matched (a : Prepared) (expected : Bool) : Action → Bool
  | (.normal (.primitive (.flag b)),[.trap i owner .get [.object obj]],_) =>
    decide (b = expected) && decide (i = a.proxy) &&
      decide (owner = a.link.handler) && decide (obj = a.link.target)
  | _ => false

theorem matched_event {a b out} (ok : matched a b out = true) :
    ∃ t, out = (.normal (flag b),[called a.proxy a.link .get],t) := by
  unfold matched at ok
  split at ok
  · obtain ⟨left,target⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨left,handler⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨answer,proxy⟩ := Bool.and_eq_true_iff.mp left
    rw [of_decide_eq_true answer,of_decide_eq_true proxy,
      of_decide_eq_true handler,of_decide_eq_true target]
    exact ⟨_,rfl⟩
  · cases ok

def check (p : Program) : Bool :=
  match prepare p with
  | none => false
  | some a =>
    match walk a.receiver 8 a.world a.proxy with
    | none => false
    | some out => matched a p.expected out

def Verified (p : Program) : Prop :=
  ∃ a t, prepare p = some a ∧ ∀ n, Walked a.receiver (8+n) a.world a.proxy
    (.normal (flag p.expected),[called a.proxy a.link .get],t)

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  · cases ok
  · rename_i a init
    split at ok
    · cases ok
    · rename_i out walked
      obtain ⟨t,rfl⟩ := matched_event ok
      exact ⟨a,t,init,(walk_iff.mp walked).extend⟩

end JsProof.Test262.ProxyLineage
