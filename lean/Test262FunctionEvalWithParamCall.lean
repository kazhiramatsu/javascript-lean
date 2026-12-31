import Test262FunctionEvalWithParamResolution

/-! A strict function receives the WithBaseObject of the record that actually resolved. The comparison with undefined tests only its tag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalWithParam
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def value (test : Bool) (self : V) : V :=
  if test then flag (decide (self = .undef)) else self

def result (b : Body) := value b.compare (actual b)

def applyRef (b : Body) (h : Store) (r : Record) : Option V := do
  let (.normal (base,.object i),t) ← read env h (some r) | none
  guard (i = fn)
  guard ((t.node i).isSome)
  return value b.compare (bindThis globalId b.strict (receiver base))

def evaluate (b : Body) : Option V := do
  let (.normal (some r),t) ← resolve env (heap b.obj) chain | none
  applyRef b t r

theorem evaluated (b : Body) : evaluate b = some (result b) := by
  simp only [evaluate,located,Option.bind_eq_bind,Option.bind_some]
  change applyRef b _ _ = _
  rw [applyRef,fetched]
  rcases b with ⟨s,p,q⟩
  cases p with
  | empty | shadow => rfl
  | masked b => cases b <;> rfl

inductive Called (b : Body) : V → Prop where
  | invoke :
    Resolves env (heap b.obj) chain (.normal (some r),t) →
    read env t (some r) = some (.normal (r,.object fn),u) →
    u.node fn = some (FunctionNew.ordinaryFunction "g" 0 base.nodes.length) →
    Called b (value b.compare (bindThis globalId b.strict (receiver r)))

theorem called (b : Body) : Called b (result b) :=
  .invoke (resolves _) (fetched _) (installed _)

theorem forced {b v} (run : Called b v) : v = result b := by
  cases run with
  | invoke resolved _ _ =>
    have eq := Option.some.inj ((Compound.Env.resolve_iff.mpr resolved).symm.trans (located _))
    injection eq with ownerEq _
    cases ownerEq
    rfl

end JsProof.Test262.FunctionEvalWithParam
