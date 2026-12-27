import Test262RegexpFlagProbes

/-! propertyHelper.js probes only supplied fields. The function data
properties support the full readback/write/delete probe. On the accessor
itself only enumerability and configurability are admitted. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagProperty
open Objects
open Values (Datum)

inductive Focus where
  | owner
  | function (k : Meta)
  deriving Repr, Lean.ToExpr

structure Program where
  site : Site
  probes : List Probe
  focus : Focus
  value : Option Datum
  writable : Option Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  p.probes.all (Probe.check p.site) && decide (p.enumerable = false ∧ p.configurable = true) &&
    match p.focus with
    | .owner => decide (p.value = none ∧ p.writable = none)
    | .function k => decide (p.writable = some false) &&
        p.value.all (Harness.same (k.value p.site))

def Tested (p : Program) : Prop :=
  let s := p.site
  match p.focus with
  | .owner =>
    p.value = none ∧ p.writable = none ∧
      s.result.node StringFlags.prototype = some StringFlags.origin ∧
      StringFlags.origin.own s.key = some (.accessor (some s.fn) none p.enumerable p.configurable) ∧
      ¬ Properties.Enumerates s.result StringFlags.prototype s.key ∧ Deleted s
  | .function k =>
    p.writable = some false ∧ (∀ v, p.value = some v → k.value s = v) ∧
      s.result.node s.fn = some s.function ∧
      s.function.own k.key = some (.data (.primitive (k.value s)) false p.enumerable p.configurable) ∧
      ∀ call, ∃ after,
        Properties.Probed call s.result s.fn k.key (.primitive (k.value s)) k.trial false after

def Verified (p : Program) := Before p.site p.probes ∧ Tested p

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨tests,attrs⟩,target⟩ := ok
  refine ⟨before _ tests,?_⟩
  rw [Tested]
  cases mode : p.focus with
  | owner =>
    rw [mode] at target
    obtain ⟨v,w⟩ := of_decide_eq_true target
    refine ⟨v,w,holder _,?_,hidden _,deleted _⟩
    rw [attrs.1,attrs.2]
    exact (nodes _).2.1
  | function k =>
    rw [mode] at target
    obtain ⟨w,v⟩ := (Bool.and_eq_true ..).mp target
    refine ⟨of_decide_eq_true w,?_,function _,?_,probed _ _⟩
    · intro expected eq
      rw [eq] at v
      exact (Harness.same_iff _ _).mp v
    · rw [attrs.1,attrs.2]
      exact data _ _

end JsProof.Test262.RegexpFlagProperty
