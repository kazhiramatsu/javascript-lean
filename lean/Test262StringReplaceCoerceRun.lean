import Test262StringReplaceCoerceInvoke

/-! Catch a freshly created instance in this realm. Verify that
the TypeError constructor and its prototype are still reachable
after the write to Object.prototype or Number.prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceCoerce
open Objects
open Values (Number Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (numberProto objectId numbers Frame)


def bindings : List RegExpMatch.Lookup :=
  [⟨globalId,key "TypeError",.object typeCtor⟩,
   ⟨typeCtor,key "prototype",.object typePrototype⟩]

def observe (h : World) (expected : Bool) : Option World := do
  guard (decide (h.extra.ticks = ["valueOf","toString"]))
  let (e,t) := h.allocate (StringScripts.proto typePrototype)
  guard (RegExpMatch.resolve t bindings)
  let actual ← Lineage.contains t e typePrototype
  guard (actual && decide (actual = expected))
  return t

def Observed (h : World) (expected : Bool) (t : World) :=
  h.extra.ticks = ["valueOf","toString"] ∧ expected = true ∧
  ∃ e, h.node e = none ∧ t.node e = some (StringScripts.proto typePrototype) ∧
    RegExpMatch.Resolved t bindings ∧ Reach t e typePrototype

theorem observed (ok : observe h expected = some t) : Observed h expected t := by
  obtain ⟨_,record,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,chain,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,comparison,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have both := GeneratorMeta.guarded comparison
  rw [Bool.and_eq_true] at both
  exact ⟨of_decide_eq_true (GeneratorMeta.guarded record),
    (of_decide_eq_true both.2).symm.trans both.1,_,h.allocate_fresh (StringScripts.proto typePrototype),
    h.node_allocate _,RegExpMatch.resolved (GeneratorMeta.guarded found),
    (Lineage.contains_iff chain).mp both.1⟩

structure Program where
  value : RoundMV.Literal
  plan : Plan
  expected : Bool
  deriving Lean.ToExpr

def execute (p : Program) : Option World := do
  let (x,h) ← prepare p.value p.plan
  let u ← invoke x h
  observe u p.expected

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ x h u t, Prepared p.value p.plan x h ∧ Invoked x h u ∧ Observed u p.expected t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some t =>
    obtain ⟨⟨x,h⟩,init,rest⟩ := Assign.bind_some_iff.mp res
    obtain ⟨u,ran,seen⟩ := Assign.bind_some_iff.mp rest
    exact ⟨x,h,u,t,prepared init,invoked ran,observed seen⟩

end JsProof.Test262.StringReplaceCoerce
