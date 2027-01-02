import JModelIteratorTrapCapture

/-!
Every successful inner lookup allocates the selected method at the old heap frontier. The invariant check uses the post-allocation descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrapVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph getKey bad route link label)
open IteratorInputs (context hooks)
open IteratorShape (ordinaryFunction)
open IteratorProxy (Trap Models)
variable {c : Observer} {g : Graph} {m : Method} {d : Values.Datum}
  {p : IteratorTrap.Program} {fixed : Bool} {call : Calls Cell}
open IteratorTrap (inner)
open Proxies (honorsRead validate)

theorem checked_value {output : Response} {target : ObjectId} {k : Key}
    (ok : validate target output (fun o x => honorsRead x (o.own k)) = some (.normal v,t)) :
    output = (.normal v,t) ∧ ∃ o, t.node target = some o ∧ honorsRead v (o.own k) = true := by
  obtain ⟨result,u⟩ := output
  cases result with
  | normal x =>
    cases node : u.node target with
    | none =>
      rw [validate,Outcome.bind,node] at ok
      cases ok
    | some o =>
      rw [Proxies.validate_normal node,Proxies.checked] at ok
      split at ok
      next hit => cases ok; exact ⟨rfl,o,node,hit⟩
      · cases ok
  | _ => cases ok

theorem selected {out : Objects.Completion V}
    (ok : Ends (obtainMethod c c.outer k) h out t) (normal : out = .normal (.object fn)) :
    Ends (choose c c.handler) h (.normal (some c.factory)) h ∧
    Ends (factory c c.factory c.handler c.dummy k (.object c.outer)) h out t ∧
    ∃ o, t.node c.dummy = some o ∧ honorsRead (.object fn) (o.own k) = true := by
  subst out
  have got := obtained.mp ok
  have live : (inner c).link h c.outer = .live c.dummy c.handler := ite_eq_left rfl
  rw [Proxies.get,Proxies.dispatch,live] at got
  dsimp only at got
  cases base : (inner c).link h c.dummy <;> rw [base] at got
  case ordinary =>
    dsimp only at got
    have how : (inner c).lookup h c.handler .read = IteratorTrap.selectFactory c h c.handler .read := rfl
    rw [how,IteratorTrap.selectFactory] at got
    split at got
    next guard =>
      have decided : IteratorTrap.selectFactory c h c.handler .read = (.normal (some c.factory),h) := by
        rw [IteratorTrap.selectFactory,ite_eq_left guard]
      dsimp only [Outcome.bind] at got
      obtain ⟨fired,respect⟩ := checked_value got
      exact ⟨Flow.Linear.trace_iff.mpr ((choose_iff c _ _).trans (congrArg some decided)),
        Flow.Linear.trace_iff.mpr ((models c _ _ _ _ _ _).trans (congrArg some fired)),respect⟩
    · cases got
  all_goals cases got

theorem frontier (ok : Ends (capture c handler k) h fn t) :
    h.allocate ordinaryFunction = (fn,t) := by
  obtain ⟨rfl,read,_⟩ := captured.mp ok
  exact (fresh_closure (selected (obtained.mpr read) rfl).2.1).2.2.2.2

end JsProof.JSCert.Registered.IteratorTrapVM
