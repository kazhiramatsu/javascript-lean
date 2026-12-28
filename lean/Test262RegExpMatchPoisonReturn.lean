import Test262RegExpMatchPattern
import Test262RegExpMatchTrigger

/-! A custom species returns a different RegExp literal with one
poisoned own flag. The getter is installed using defineProperty and
the ordinary fresh implicit this remains allocated but is discarded. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchPoison
open Objects
open RegExpMatch
open RegExpFlags (Flag)
open StringScripts (World)
open RegExpMatchAll (Matcher)

structure Return where
  literal : Literal
  flag : Flag
  deriving Lean.ToExpr

def allocate (x : Return) (h : World) := StringFlags.create ⟨h,{}⟩ x.literal.flags

def construct : Callback Return := fun x h _ _ => do
  let (j,t) := allocate x h
  let w ← StringFlags.define t j x.flag.key (.getter .error)
  let m : Matcher := ⟨j,some x.literal.pattern.source,some x.literal.flags⟩
  return (.normal m,w.heap)

theorem returned (ok : construct x h i argv = some out) :
    ∃ j t w, allocate x h = (j,t) ∧ h.node j = none ∧ t.heap.node j = some StringFlags.literal ∧
      StringFlags.original t.scope j = some x.literal.flags ∧
      StringFlags.Defined t j x.flag.key (.getter .error) w ∧
      out = (Completion.normal (Matcher.mk j (some x.literal.pattern.source)
        (some x.literal.flags)),w.heap) := by
  let initial : StringFlags.Realm := ⟨h,{}⟩
  have stored := StringFlags.fresh initial x.literal.flags
  unfold construct at ok
  split at ok
  next j t alloc =>
    obtain ⟨w,defined,rest⟩ := Assign.bind_some_iff.mp ok
    change StringFlags.create initial x.literal.flags = (j,t) at alloc
    rw [alloc] at stored
    cases rest
    exact ⟨j,t,w,alloc,stored.1,stored.2.1,stored.2.2.1,StringFlags.defined defined,rfl⟩

end JsProof.Test262.RegExpMatchPoison
