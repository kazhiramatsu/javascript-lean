import Test262RegExpSweepRun

/-! A pair of complete observations. The checker computes only a
count. Its proof supplies the omitted intrinsic calls and state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSweep
open Objects
open TopLevel (Env)
open StringFlags (Realm)
open RegExpModifier (initial)
open PrimitiveHome (key)

structure Program where
  missName : String
  names : Names
  later : Bool
  direct : Trial
  repeated : Trial
  deriving Lean.ToExpr

inductive Ran (p : Program) (e : Env) : Bool → Realm → Env → Prop
  | before : NoMatch (key p.missName) p.direct initial e r z →
      AllMatch p.names p.repeated r z t f → Ran p e false t f
  | after : AllMatch p.names p.repeated initial e r z →
      NoMatch (key p.missName) p.direct r z t f → Ran p e true t f

def check (p : Program) :=
  fresh (key p.missName) p.names p.later && p.direct.test false && p.repeated.test true

def Verified (p : Program) :=
  ∃ e t f, Declared (keys (key p.missName) p.names p.later) start e ∧
    Ran p e p.later t f ∧ RegExpGlyph.Frame t.heap

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨both,repeated⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨layout,direct⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨e,declared,ne,ready,freshSlot⟩ := staged layout
  refine ⟨e,?_⟩
  cases order : p.later with
  | false =>
    obtain ⟨r,first,known⟩ := noMatch RegExpGlyph.start freshSlot direct
    obtain ⟨t,f,second,last⟩ := allMatch known (ready.keep ne (text p.direct.input.value)) repeated
    rw [order] at declared
    exact ⟨t,f,declared,.before first second,last⟩
  | true =>
    obtain ⟨r,z,first,known⟩ := allMatch RegExpGlyph.start ready repeated
    obtain ⟨t,second,last⟩ := noMatch known (first.keep ne freshSlot) direct
    rw [order] at declared
    exact ⟨t,_,declared,.after first second,last⟩

end JsProof.Test262.RegExpSweep
