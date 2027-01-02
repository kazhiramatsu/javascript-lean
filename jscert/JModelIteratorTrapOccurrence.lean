import JModelIteratorTrapReflect

/-!
Invert an outer get which did not take the invalid path. The new closure, pre-trap log write, subsequent target read and final proxy validation occur on the same path.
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
open IteratorTrap (proxy)
open Proxies (validate honorsRead)
open IteratorAuditLog (record)

def access (g : Graph) (k : Key) :=
  request (proxy g) (lookup g.relay .read) (trap g) context.hooks.call g.proxy k (.object g.proxy)

theorem access_iff : Ends (access g k) h answer.1 answer.2 ↔
    Iteration.ProxyGuard.read (proxy g) context g.proxy h k = some answer := by
  rw [relation,Flow.Linear.runs_iff,access,request_eq (select g) (model g)]
  rfl

def Supported (out : Response) := ∀ st, out ≠ IteratorTrace.stuck st

def Occurrence (g : Graph) (h : Memory) (k : Key) (out : Response) :=
  ∃ fn u t direct,
    Ends (capture g.relay g.relay.outer getKey) h fn u ∧
    h.allocate ordinaryFunction = (fn,u) ∧
    Ends (record g.relay.log "get"
      (Reflection.Trap.arguments root g.target u (.read k (.object g.proxy))).1) u () t ∧
    Ends (IteratorConversion.get hooks g.target k (.object g.proxy)) t direct.1 direct.2 ∧
    validate g.target direct (fun o x => honorsRead x (o.own k)) = some out

theorem occurrence (seen : Ends (access g k) h answer.1 answer.2)
    (ok : Supported answer) : Occurrence g h k answer := by
  have got := access_iff.mp seen
  have live : (proxy g).link h g.proxy = .live g.target g.relay.outer := ite_eq_left rfl
  rw [Iteration.ProxyGuard.read,Proxies.get,Proxies.dispatch,live] at got
  dsimp only at got
  cases base : (proxy g).link h g.target <;> rw [base] at got
  case ordinary =>
    dsimp only at got
    rw [show (proxy g).lookup h g.relay.outer .read =
      IteratorTrap.lookup g.relay h g.relay.outer .read from rfl,IteratorTrap.lookup] at got
    cases trapId : IteratorTrap.capture g.relay h g.relay.outer (key (label .read)) with
    | none =>
      rw [trapId] at got
      exact False.elim (ok h (Option.some.inj got).symm)
    | some pair =>
      obtain ⟨idx,u⟩ := pair
      rw [trapId] at got
      dsimp only [Outcome.bind] at got
      rw [show (proxy g).read u idx g.relay.outer g.target k (.object g.proxy) =
          IteratorTrap.read g u idx g.relay.outer g.target k (.object g.proxy) from rfl,
        IteratorTrap.read] at got
      cases reflected : IteratorTrap.reflect g u idx g.relay.outer g.target k (.object g.proxy) with
      | none =>
        rw [reflected] at got
        exact False.elim (ok u (Option.some.inj got).symm)
      | some out =>
        rw [reflected] at got
        have capturedId := captured.mpr (IteratorTrap.captured trapId)
        obtain ⟨_,args,t,made,logged,read⟩ := IteratorTrap.reflected reflected
        cases made
        exact ⟨idx,u,t,out,capturedId,frontier capturedId,IteratorAuditLog.recorded.mpr logged,
          Flow.Linear.trace_iff.mpr ((IteratorConversion.get_eq _ _ _ _ _).trans
            (Objects.get_iff.mp read)),got⟩
  all_goals cases got

end JsProof.JSCert.Registered.IteratorTrapVM
