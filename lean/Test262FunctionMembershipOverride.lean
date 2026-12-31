import Test262FunctionMembershipDefinition

/-! The boolean heap state denotes the lexical passed cell. The first successful call reads inst.foo with the original argument as receiver before returning its independent boolean. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def memory (foo start : Bool) : Heap Bool := ⟨(configured foo).nodes,start⟩

def dormant : Objects.Calls Bool := fun _ _ _ h => (.typeError,h)
def read (h : Heap Bool) (i : ObjectId) (k : Key) :=
  Objects.get dormant h i k (.object i) 4

def writes (answer : Bool) (h : Heap Bool) (f self : ObjectId) (v : V) :
    Option (Outcome Bool Bool) := do
  guard (f = overrideFn ∧ self = localFn)
  let .object i := v | none
  let (.normal (.primitive (.flag x)),t) ← read h i (key "foo") | none
  return (.normal answer,{t with extra := x})

def effect (result : Bool) : RelationOrder.InstanceOps Bool where
  ordinary := {
    callable := fun _ => callable
    target := fun _ _ => none
    delegate := fun _ _ _ => none
    prototype := fun h i => read h i (key "prototype")
    walk := HasInstance.ordinaryWalk
  }
  handler h i := read h i tag
  invoke := writes result

structure Site where
  start : Bool
  foo : Bool
  answer : Bool
  compared : Bool
  observed : Bool
  deriving Lean.ToExpr

def Site.valid (s : Site) := decide (s.answer = s.compared) && decide (s.foo = s.observed)

def Effects (s : Site) :=
  let h := memory s.foo s.start
  let t := memory s.foo s.observed
  Defined (dataHeap s.foo) localFn false overrideFn (configured s.foo) ∧
    Get dormant h localFn tag (.object localFn) 4 (.normal (.object overrideFn),h) ∧
    Get dormant h 15 (key "foo") (.object 15) 4 (.normal (flag s.foo),h) ∧
    (effect s.answer).Applied h (.object 15) (.object localFn) (.normal s.compared,t)

theorem effects {s : Site} (ok : s.valid = true) : Effects s := by
  obtain ⟨start,foo,answer,compared,observed⟩ := s
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have ca : answer = compared := of_decide_eq_true a
  have ob : foo = observed := of_decide_eq_true b
  subst compared observed
  exact ⟨(configurable_own foo false).1,get_iff.mpr rfl,get_iff.mpr rfl,
    RelationOrder.InstanceOps.run_iff.mp (by rfl')⟩

end JsProof.Test262.FunctionMembership
