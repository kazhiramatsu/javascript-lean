import JModelAsiBudget

/-!
The expansion of one statement uses the induction hypothesis only at
loop requests. An abrupt left statement contributes no obligations for
the unreachable right statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiMachine
open Test262 Test262.Asi
open Values (Datum)
open Flow (Plan)

variable {s t u : Asi.Scope} {p : Asi.Stmt} {c : Asi.Completion}
  {g : Body} {v : Datum} {b : Bool} {q : Head}

theorem eventually (ok : Allows (compile p) s c t) : Eventually p s c t := by
  induction p generalizing s t c with
  | sequence a d left right => exact sequence_ok left right ok
  | choose cond a d left right => exact choose_ok left right ok
  | loop name header body _ =>
    rw [compile] at ok
    obtain ⟨out,u,start,req⟩ := RequestLayer.bind.mp ok
    obtain ⟨n,more⟩ := requested.mp req
    refine ⟨n,?_⟩
    intro fuel ge
    change (do
      let (_,v) ← header.start.eval s
      iterate ⟨name,header.test,header.next,body⟩ fuel fuel true .undef v) = _
    rw [seen.mp start]
    exact more fuel ge fuel ge
  | after body cond stop _ =>
    rw [compile] at ok
    obtain ⟨n,more⟩ := requested.mp ok
    exact ⟨n,fun fuel ge => more fuel ge fuel ge⟩
  | _ => exact ⟨0,fun _ _ => seen.mp ok⟩

theorem stable_turn {step : Asi.Turn}
    (ok : Allows (turn q) s step t) :
    ∃ n, ∀ fuel, n ≤ fuel →
      (q.code.instance (Asi.evaluate fuel q.code.stmt)).turn q.before q.previous s =
        some (step,t) := by
  rw [turn] at ok
  obtain ⟨go,u,tested,rest⟩ := RequestLayer.bind.mp ok
  have passed := seen.mp tested
  cases go with
  | false =>
    refine ⟨0,?_⟩
    intro fuel _
    rw [turn_eq]
    cases q
    rw [passed]
    exact congrArg some (Prod.ext
      (show Asi.Turn.done (Asi.normal _) = step ∧ u = t from rest).1
      (show Asi.Turn.done (Asi.normal _) = step ∧ u = t from rest).2)
  | true =>
    obtain ⟨out,z,ran,last⟩ := RequestLayer.bind.mp rest
    obtain ⟨n,post⟩ := eventually ran
    refine ⟨n,?_⟩
    intro fuel ge
    rw [turn_eq]
    cases q
    rw [passed]
    dsimp only [Bind.bind,Option.bind,Bool.not_true,ite_false,Bool.false_eq_true]
    rw [post fuel ge]
    exact seen.mp last

end JsProof.JSCert.Registered.AsiMachine
