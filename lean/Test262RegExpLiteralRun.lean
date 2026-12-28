import Test262RegExpLiteralObserve

/-! Both exec and test use the same literal allocation and ordinary
method lookup. The optional script binding denotes an immutable
primitive in this closed grammar. No user callback occurs. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLiteral
open Objects
open StringScripts (World)
open RegExpCursor (Context create invoke Invoked invoked Evaluate)
open RegExpSyntax (Literal)

structure Program where
  source : Literal
  call : Call
  deriving Lean.ToExpr

def Call.argument (c : Call) : Evaluate := fun h => some (.primitive c.input,h)

def step (rx : Context) (h : World) (c : Call) : Option World := do
  let (.normal v,t) ← invoke rx c.method h c.argument | none
  observe t v c.goal

def Checked (rx : Context) (h : World) (c : Call) (u : World) :=
  ∃ v t, Invoked rx c.method h c.argument (.normal v,t) ∧ Observed t v c.goal u

theorem checked (ok : step rx h c = some u) : Checked rx h c u := by
  obtain ⟨⟨result,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | typeError | throwValue => cases done
  | normal v => exact ⟨v,t,invoked hit,observed done⟩

theorem dispatch (route : Checked rx h c u) :
    (c.method.lookup rx.id).Read h ∧
    ∃ v t, RegExpCursor.Called rx c.method h (.primitive c.input) (.normal v,t) ∧
      Observed t v c.goal u := by
  obtain ⟨v,t,⟨read,a,w,arg,called⟩,seen⟩ := route
  cases arg
  exact ⟨read,v,t,called,seen⟩

abbrev initial := RegExpOperand.initial
def check (p : Program) := let (rx,h) := create p.source initial; (step rx h p.call).isSome

def Verified (p : Program) :=
  let (rx,h) := create p.source initial
  initial.node rx.id = none ∧ h.node rx.id = some StringFlags.literal ∧
    rx.code = p.source.code ∧ ∃ u, Checked rx h p.call u

theorem verified (ok : check p = true) : Verified p := by
  have alloc := RegExpCursor.allocated p.source initial
  unfold check at ok
  unfold Verified
  generalize create p.source initial = record at ok alloc ⊢
  obtain ⟨rx,h⟩ := record
  dsimp only at ok alloc ⊢
  cases hit : step rx h p.call with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨alloc.1,alloc.2.1,alloc.2.2,t,checked hit⟩

end JsProof.Test262.RegExpLiteral
