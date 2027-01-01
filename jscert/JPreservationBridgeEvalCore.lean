import JPreservationBridgeEvalRows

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

abbrev Projectors := ∀ cfg : Input, Projects (Execution.Derives cfg)

theorem prior (all : Projectors) : Lift withPrior cfg strict := by
  rintro a obs file o ⟨first,p,link⟩
  obtain ⟨ts,scan,_⟩ := link.text
  exact replay (a := a) (o := o) (old := some (p.legacy first)) scan
    (p.alignment (all cfg) first strict) link.legacy.same link.legacy.certified.exact
    (p.plan (st := evalStart strict) (cx := evalCaller strict)
      (all _) (eval_state strict) (eval_context_ok strict) (eval_alloc strict) first)

theorem solo (all : Projectors) : Lift standalone cfg strict := by
  rintro a obs file o ⟨q,link⟩
  obtain ⟨ts,scan,_⟩ := link.text
  exact replay (a := a) (o := o) (old := q.old) scan
    (q.alignment (all cfg) strict) link.legacy.same link.legacy.certified.exact
    (.first (q.effect (st := evalStart strict) (cx := evalCaller strict)
      (all _) (eval_state strict) (eval_context_ok strict) (eval_alloc strict)))

theorem post_test (all : Projectors) : Lift Posted.post cfg strict := by
  rintro a obs file o ⟨p,link⟩
  obtain ⟨ts,scan,_⟩ := link.text
  exact replay (a := a) (o := o) (old := p.old) scan
    (p.alignment (all cfg) strict) link.legacy.same link.legacy.certified.exact
    (p.plan (st := evalStart strict) (cx := evalCaller strict)
      (all _) (eval_state strict) (eval_context_ok strict))

theorem component {α : Type} {grammar : Statements.Grammar α} (all : Projectors)
    (rule : ∀ (x : α) {cfg : Input}, Projects (Execution.Derives cfg) →
      Statements.Law cfg (grammar.component x)) :
    Lift grammar.fragment cfg strict := by
  rintro a obs file o ⟨xs,x,_,link⟩
  obtain ⟨ts,scan,_⟩ := link.text
  let parser := configure cfg (units a.text) strict (terms xs ++ [(grammar.component x).code])
  have law := rule x (all parser)
  exact replay (a := a) (o := o) (old := (grammar.component x).prior xs) scan
    (law.alignment xs strict) link.legacy.same link.legacy.certified.exact
    (law.plan (st := evalStart strict) (cx := evalCaller strict)
      (all parser) xs (eval_state strict) (eval_context_ok strict))

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
