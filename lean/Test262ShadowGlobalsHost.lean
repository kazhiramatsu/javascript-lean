import Test262ShadowGlobals

/-!
ECMA-262 §9.3.1 allows a distinct global this binding. Holding the
ordinary global's prototype fixed does not fix Object.getPrototypeOf(globalThis).
No host data or engine trace is a logical premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGlobals
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

/-- A projection of §9.3.1. Object 4 is the global in both heaps.
The last node is an independent object a host can choose for global this. -/
def withThis (receiver : ObjectId) : Realm :=
  let ctor : Object := { properties :=
    [(varKey "prototype", .data (.object 0) false false false)] }
  let globals := (global 0).put (varKey "globalThis") (.data (.object receiver) true false true)
  ⟨[objectProto,ctor,{},{},globals,{}],()⟩

def probe (h : Realm) : Option Bool := do
  let (.normal (.object ctor),m) ← atReceiver h (varKey "Object") | none
  let (.normal (.object receiver),n) ← atReceiver m (varKey "globalThis") | none
  let (.normal actual,t) ← Lineage.direct n receiver | none
  let (.normal standard,_) ← get access t ctor (varKey "prototype") (.object ctor)
    t.nodes.length | none
  return decide (actual = standard)

theorem host_global (receiver : ObjectId) :
    Lineage.direct (withThis receiver) 4 = some (.normal (.object 0),withThis receiver) ∧
    ((withThis receiver).node 4).map Object.extensible = some true ∧
    atReceiver (withThis receiver) (varKey "globalThis") =
      some (.normal (.object receiver),withThis receiver) := ⟨rfl,rfl,rfl⟩

theorem host_choices : probe (withThis 4) = some true ∧ probe (withThis 5) = some false :=
  ⟨rfl,rfl⟩

/-- The Test262 expectation is the default-host outcome. Its first inner
assertion can already distinguish the two assignments of global this.
The alternate result does not identify an engine's internal topology. -/
theorem observed_choices (ok : Pass 2 strict scriptSource) :
    (∃ ts p, LexedWith lex strict scriptSource ts ∧ parse ts = some p ∧
      p.scenario = .ordinary [true,true,true,true,true]) ∧
    probe (withThis 4) = some true ∧ probe (withThis 5) = some false := by
  obtain ⟨ts,p,raw,parsed,_,_,checks⟩ := ok
  refine ⟨⟨ts,p,raw,parsed,?_⟩,host_choices⟩
  cases s : p.scenario with
  | available => rw [s] at checks;cases checks.1
  | config => rw [s] at checks;cases checks.1.1
  | ordinary ys =>
    rw [s] at checks
    exact congrArg Scenario.ordinary checks.1.2

end JsProof.Test262.ShadowGlobals
