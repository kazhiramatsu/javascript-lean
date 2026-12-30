import Test262DateTextBrandSetup

/-! Old references and their missing internal slots are stable under
fresh error allocation. A proxy may still point to a Date and fail. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateTextBrand
open Objects Dates
open DateNoSlot (realm Ready W)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

inductive Primitive where
  | value (d : Values.Datum)
  | iterator
  deriving Lean.ToExpr

def Primitive.self : Primitive → V
  | .value d => .primitive d
  | .iterator => .symbol 1

inductive Missing (w : W) : V → Prop where
  | literal : Missing w (.primitive d)
  | heap : DateBrand.Bare w v → Missing w v

inductive All (w : W) : List V → Prop where
  | done : All w []
  | cons : Missing w v → All w vs → All w (v::vs)

theorem keep {w u : W} (h : All w vs) (extendsOld : w.extendsHeap u) : All u vs := by
  induction h with
  | done => exact .done
  | cons item _ rest =>
    refine .cons ?_ rest
    cases item with
    | literal => exact .literal
    | heap hit => exact .heap (hit.keep extendsOld)

theorem absent {w : W} (h : Missing w v) : w.slot v = none := by
  cases h with
  | literal => rfl
  | heap b => exact b.empty

theorem references (now : Reading) : All (proxy now) refs := by
  have h := present now
  exact .cons (.heap (.plain h.ordinary rfl))
    (.cons (.heap (.plain h.arrayNode rfl))
      (.cons (.heap (.plain h.regExp rfl))
        (.cons (.heap (.plain h.prototype rfl))
          (.cons (.heap (.plain (o:={}) rfl rfl)) .done))))

theorem primitives (w : W) (xs : List Primitive) : All w (xs.map Primitive.self) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    cases x with
    | value => exact .cons .literal ih
    | iterator => exact .cons (.heap .symbol) ih

theorem proxy_boundary (now : Reading) :
    (proxy now).slot (.object targetId) = some (targetId,millis now) ∧
    DateBrand.Rejected (proxy now) (.object proxyId) [] :=
  ⟨(present now).stored,fun _ => (rejected_iff []).mpr (present now).missing⟩

end JsProof.Test262.DateTextBrand
