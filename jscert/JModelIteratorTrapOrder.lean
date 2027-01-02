import JModelIteratorTrapInvocation

/-!
An invalid callback forces the method trap and return trap in sequence. The proof recovers both log writes, independently of any expected strings.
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
open IteratorReturn (optional)
open Assignment.Closing (returnKey)
open IteratorAuditLog (record_order)
open IteratorTrap (entry)

theorem supported {final : IteratorReturn.Returned} (called :
    Ends (optional context.hooks g.proxy answer.1) answer.2 final z)
    (clean : (data z).invalid = false) : Supported answer := by
  intro st eq
  subst answer
  cases relation.mp called
  cases clean

theorem order (run : Invoked g h m d z) :
    ∃ t reply final,
      Occurrence g h (key m.label) (.normal (.object m.id),t) ∧
      Occurrence g t returnKey reply ∧
      Ends (optional context.hooks g.proxy reply.1) reply.2 final z := by
  obtain ⟨t,read,_,entered,clean⟩ := run
  obtain ⟨exit,u,final,op,called⟩ := (IteratorProxyGate.invalid
    (show context.callable t (.primitive d) = false from rfl)).mp entered
  have valid : Supported (exit,u) := supported (g := g) called clean
  exact ⟨t,(exit,u),final,occurrence read (fun _ bad => by cases bad),occurrence op valid,called⟩

theorem appends {text : Values.Text} (seen : Occurrence g h (.string text) answer) :
    ∃ fn u n mid t direct,
      h.allocate ordinaryFunction = (fn,u) ∧
      n+1 ≤ Arrays.maxLength ∧
      Ends (IteratorCollect.put g.relay.log n (entry "get" text)) u () mid ∧
      Ends (IteratorCollect.finish g.relay.log (n+1)) mid () t ∧
      Ends (IteratorConversion.get hooks g.target (.string text) (.object g.proxy)) t direct.1 direct.2 ∧
      Proxies.validate g.target direct (fun o x => Proxies.honorsRead x (o.own (.string text))) = some answer := by
  obtain ⟨fn,u,t,direct,_,fresh,wrote,read,checked⟩ := seen
  obtain ⟨label,obj,n,mid,eq,_,_,small,put,done⟩ := record_order wrote
  have same : text = label := Option.some.inj eq
  subst label
  exact ⟨fn,u,n,mid,t,direct,fresh,small,put,done,read,checked⟩

end JsProof.JSCert.Registered.IteratorTrapVM
