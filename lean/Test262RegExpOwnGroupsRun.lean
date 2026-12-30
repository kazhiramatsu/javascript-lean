import Test262RegExpOwnGroupsValue

/-! A second direct exec follows the destructive property check in
the same heap. Destructuring loads groups from the selected result
and every subsequent observation uses its retained identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpOwnGroups
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)

open RegExpGroupView (Bound bound)
open RegExpResultProbe (untouched untouched_ok)

structure Program where
  before : Monitor
  name : String
  expr : RegExpMeasured.Expr
  indexed : Bool
  field : String
  expected : Expect
  deriving Lean.ToExpr

def Program.names (p : Program) := p.before.names ++ [p.name]

def run (p : Program) : Option World := do
  let e ← RegExpTrack.start initial false p.names
  let (a,h) ← monitor p.before e initial
  let (.object i,u) ← evaluate p.expr h | none
  let j ← root p.indexed i u
  let g ← RegExpShadow.ref j u
  let _ ← a.initialize (key p.name) (.object g)
  let t ← checkValue g (key p.field) u p.expected
  guard (noParent t g && untouched p.before.counter t)
  return t

structure Ran (p : Program) (t : World) : Prop where
  steps : ∃ e a h i u j g b,
    (∀ strict, RegExpTrack.Started initial strict false p.names e) ∧
    Monitored p.before e initial a h ∧ Evaluated p.expr h (.object i) u ∧
    Root i u p.indexed j ∧ RegExpShadow.Group j g u ∧
    (∀ strict, Bound strict a p.name g b) ∧
    Inspected g (key p.field) u p.expected t ∧ NoParent t g
  sideEffects : t.extra.ticks = [] ∧ t.extra.read p.before.counter = some RegExpResultProbe.zero

theorem ran (ok : run p = some t) : Ran p t := by
  obtain ⟨e,start,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,h⟩,before,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨v,u⟩,call,more⟩ := Assign.bind_some_iff.mp more
  cases v with
  | primitive | symbol => cases more
  | object i =>
    obtain ⟨j,base,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨g,group,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨b,cell,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,result,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,observe,last⟩ := Assign.bind_some_iff.mp more
    cases last
    obtain ⟨nullProto,counter⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded observe)
    exact ⟨⟨e,a,h,i,u,j,g,b,fun strict => RegExpTrack.started strict start,monitored before,
      evaluated call,rooted base,RegExpShadow.reference group,fun strict => bound strict cell,
      inspected result,no_parent nullProto⟩,untouched_ok counter⟩

def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ t, Ran p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,ran hit⟩

end JsProof.Test262.RegExpOwnGroups
