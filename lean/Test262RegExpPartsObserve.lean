import Test262RegExpPartsRealm

/-! Reuse actual Array.isArray, ordinary descriptors and SameValue
observations. Successful arrays carry the provenance of the allocation
inside the split operation. Abrupt paths preserve the matcher heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpParts
open Objects
open StringScripts (World State)
open RegExpItems (Goal)

inductive Expected where
  | array (goals : List Goal)
  | failure (harness : Bool)
  | ignore
  deriving Lean.ToExpr

abbrev Reply := Outcome State Objects.Value

def inspect : Expected → Reply → Option World
  | .array goals,(.normal (.object i),t) =>
    if (t.node i).isSome && goals.all (RegExpItems.inspect t i) then some t else none
  | .failure b,out => RegExpProtocol.inspect (.failure b) out
  | .ignore,out => RegExpProtocol.inspect .ignore out
  | _,_ => none

inductive Observed : Expected → Reply → World → Prop where
  | array : RegExpArrayResult.Classified 1 i t →
      (∀ g ∈ goals, RegExpItems.Observed t i g) →
      Observed (.array goals) (.normal (.object i),t) t
  | failed : RegExpProtocol.Observed (.failure b) out u → Observed (.failure b) out u
  | ignored : RegExpProtocol.Observed .ignore out u → Observed .ignore out u

theorem observed {lib : RegExpSplit.Ops State} (proto : lib.prototype = 1)
    (ran : RegExpSplit.Applied lib h v arg lim out)
    (ok : inspect expected out = some t) : Observed expected out t := by
  unfold inspect at ok
  split at ok
  next goals i u =>
    split at ok
    next good =>
      cases ok
      obtain ⟨existsNode,all⟩ := Bool.and_eq_true_iff.mp good
      cases hit : t.node i with
      | none => rw [hit] at existsNode;cases existsNode
      | some obj =>
        have classified := RegExpSplit.classified ran hit
        rw [proto] at classified
        exact .array classified (RegExpItems.every classified all)
    next => cases ok
  next => exact .failed (RegExpProtocol.observed ok)
  next => exact .ignored (RegExpProtocol.observed ok)
  next => cases ok

end JsProof.Test262.RegExpParts
