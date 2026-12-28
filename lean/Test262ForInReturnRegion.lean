import Test262ForInReturnLaws
import Test262ForOfSyntax

/-!
Return propagation through a catch, an unused catch and a finally
body. One increment precedes each admitted return. The abrupt-control
theorem is parametric in the incoming counters. The Script clients only
increment the exact Number zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInReturn
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open JsProof.Objects.ForIn (Step Cursor step step_iff start unpack)
open ForOf (Scalar Exit)
open ForOf (Fault Region Act Counters CounterEvent sameNat)
open GeneratorMeta (ascii)

inductive Place where
  | direct | recover | attempt | cleanup
  deriving Lean.ToExpr, DecidableEq

/-- A distinct abrupt tag, reserved for the fixed harness poison call.
Successful paths never perform that call. -/
def poison := Fault.custom

def leave (x : Scalar) : Act := .count (.leave x) poison

def region (x : Scalar) : Place → Region
  | .direct => .direct (leave x)
  | .recover => .guarded (.raise .ordinary) (some (leave x)) none poison
  | .attempt => .guarded (leave x) (some (.raise poison)) none poison
  | .cleanup => .guarded .nothing none (some (leave x)) poison

def act (place : Place) (x : Scalar) : Body Counters := fun k h =>
  let (e,s) := (region x place).eval (h.extra.put (.text k))
  some (e,{h with extra := s})

def entered (place : Place) (s : Counters) : Counters :=
  match place with
  | .recover => s.log (.caught .ordinary)
  | .cleanup => s.log .finallyBlock
  | _ => s

def after (place : Place) (h : Heap Counters) (k : Text) : Heap Counters :=
  {h with extra := (entered place (h.extra.put (.text k))).bump}

theorem returned (place : Place) (x : Scalar) (k : Text) (h : Heap Counters) :
    act place x k h = some (.leave x,after place h k) := by cases place <;> rfl

theorem post (place : Place) (h : Heap Counters) (k : Text) :
    (after place h k).nodes = h.nodes ∧
    (after place h k).extra.current = some (.text k) ∧
    (after place h k).extra.i = h.extra.i + 1 := by
  cases place <;> exact ⟨rfl,rfl,rfl⟩

theorem stops {h : Heap Counters} {c next k} (visible : Step h c (.emit k next))
    (place : Place) (x prior : Scalar) (labels : List String) :
    Trace (act place x) labels 1 prior h c ⟨[k],.leave x,after place h k⟩ :=
  .stop (e := .leave x) visible (returned place x k h) rfl

theorem first_visible {h : Heap Counters} {c next k} (visible : Step h c (.emit k next))
    (place : Place) (x prior : Scalar) (labels : List String) (fuel : Nat) :
    run (act place x) labels fuel prior h c = some ⟨[k],.leave x,after place h k⟩ ↔ 1 ≤ fuel :=
  (stops visible place x prior labels).exact

theorem bypass (x : Scalar) (trailing : Fault) :
    ForOf.followed (Exit.leave x).finish (.raised trailing) = .leave x := rfl

end JsProof.Test262.ForInReturn
