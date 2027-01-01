import JPreservationBridgeEvalCore

namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
open Concrete Total Total.Heap Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Assertion Observation Scalar)
open Local (evalStart evalCaller evalAddress eval_state eval_context_ok eval_alloc configure)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {file : Prog} {strict : Bool} {a : Assertion} {obs : Observation}
  {o executed : Out} {f g : Fragment} {tests : List Assertion} {events : List Observation}

theorem branch {α : Type} (d : Cases.Decoder α) (all : Projectors) :
    Lift d.grammar.fragment cfg strict :=
  component (grammar := d.grammar) all (fun x {_} bridge =>
    (d.valid x.val.2 bridge).law bridge x.property)

theorem posted (all : Projectors) : Lift Posted.complete cfg strict :=
  Lift.merge (Lift.merge (prior all) (solo all)) (post_test all)

theorem labeled (all : Projectors) : Lift Outer.complete cfg strict :=
  Lift.merge (posted all)
    (component (grammar := Outer.grammar) all (fun x {_} bridge => x.law bridge))

theorem switched (all : Projectors) : Lift DefaultCases.complete cfg strict :=
  Lift.merge (Lift.merge (labeled all) (branch Cases.withoutDefault all))
    (branch DefaultCases.withDefault all)

theorem counted (all : Projectors) : Lift Counted.complete cfg strict :=
  Lift.merge (switched all)
    (component (grammar := Counted.grammar) all (fun x {_} bridge => x.law bridge))

theorem sloppy (all : Projectors) : Lift WithScopes.complete cfg false := by
  rintro a obs file o ⟨xs,x,_,link⟩
  obtain ⟨ts,scan,_⟩ := link.text
  let p := WithScopes.grammar.component x
  let parser := configure cfg (units a.text) false (terms xs ++ [p.code])
  have law := WithScopes.Body.law x (all parser) false
  exact replay (a := a) (o := o) (old := p.prior xs) (strict := false) scan
    (law.alignment xs) link.legacy.same link.legacy.certified.exact
    (law.plan (all parser) xs)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
