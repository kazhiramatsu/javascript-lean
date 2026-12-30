import Test262RegExpResultProbeTarget

/-! Installation, direct exec and descriptor probes share the heap.
The counter is initialized in the lexical environment and mirrored in
the StringScripts state. Both views are read before verifyProperty. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)


structure Monitor where
  counter : String
  site : Site
  inherited : Text
  result : Destination
  expr : RegExpMeasured.Expr
  count : Nat
  field : Text
  flags : Flags
  deriving Lean.ToExpr

def Monitor.names (m : Monitor) := m.counter :: m.result.names

def inspectCounter (m : Monitor) (e : Env) (h : World) :=
  untouched m.counter h && decide (m.count = 0) &&
    decide (e.read (.script false) (key m.counter) = some zero)

def Observed (m : Monitor) (e : Env) (h : World) :=
  h.extra.ticks = [] ∧ h.extra.read m.counter = some zero ∧ m.count = 0 ∧
    ∀ strict, e.read (.script strict) (key m.counter) = some zero

theorem observed (ok : inspectCounter m e h = true) : Observed m e h := by
  obtain ⟨a,read⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,eq⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨ticks,value⟩ := untouched_ok b
  exact ⟨ticks,value,of_decide_eq_true eq,
    fun strict => (RegExpSequence.either_read _ _ strict).trans (of_decide_eq_true read)⟩

def monitor (m : Monitor) (e : Env) (h : World) : Option (Env × World) := do
  let a ← e.initialize (key m.counter) zero
  let u ← install m.site (.string m.inherited) (countFromZero m.counter h)
  let (.object i,w) ← evaluate m.expr u | none
  let (j,b) ← save a w m.result i
  guard (inspectCounter m b w)
  let t ← verify w j m.field m.flags
  return (b,t)

structure Monitored (m : Monitor) (e : Env) (h : World) (b : Env) (t : World) : Prop where
  effects : ∃ a u i w j, e.initialize (key m.counter) zero = some a ∧
    Installed m.site (.string m.inherited) (countFromZero m.counter h) u ∧
    Evaluated m.expr u (.object i) w ∧ Saved a w m.result i j b ∧ Observed m b w ∧
    VerifiedAt w j m.field m.flags t
  noCalls : t.extra.ticks = []
  final : t.extra.read m.counter = some zero

theorem monitored (ok : monitor m e h = some (b,t)) : Monitored m e h b t := by
  obtain ⟨a,init,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,define,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨v,w⟩,call,more⟩ := Assign.bind_some_iff.mp more
  cases v with
  | object i =>
    obtain ⟨⟨j,g⟩,binding,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,counter,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,probe,last⟩ := Assign.bind_some_iff.mp more
    cases last
    have count := observed (GeneratorMeta.guarded counter)
    have post := verified_at probe
    refine ⟨⟨a,u,i,w,j,init,installed define,evaluated call,saved binding,count,post⟩,?_,?_⟩
    · rw [post.state];exact count.1
    · rw [post.state];exact count.2.1
  | primitive | symbol => cases more

end JsProof.Test262.RegExpResultProbe
