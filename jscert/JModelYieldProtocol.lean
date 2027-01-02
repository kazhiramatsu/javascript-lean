import FlowVisitSequence
import Test262YieldDelegateRules

/-!
Each delegated access or call is a VM request. The reply selects the next phase. A response may end the transaction immediately, including a failed get or call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)

abbrev Task (S : Type) := Flow.Plan S Query Response

variable {S : Type} {host : Host S} {s t : S} {q : Query}
  {p : Phase} {r : Receipt S} {n : Nat}

def expand (host : Host S) : Flow.Expansion S Query Response :=
  fun q => .action (fun s => host s q) "unsupported delegated operation"

abbrev system (host : Host S) := Flow.plain (expand host)

def consume : Nat → Phase → Task S (Receipt S)
  | 0,_ => .blocked "exhausted phase budget"
  | n+1,p =>
    .request p.query fun reply =>
      let event : Event := ⟨p.query,reply⟩
      match p.react reply with
      | .stop out => .read fun t => .done ⟨out,t,[event]⟩
      | .continueAt next =>
        (consume n next).bind fun result => .done (result.before event)

theorem query_iff {answer : Response} :
    Runs (system host) (expand host q) s answer t ↔ host s q = some (answer,t) :=
  Runs.action_iff

theorem sound (run : Runs (system host) (consume n p) s r t) :
    YieldDelegate.Trace host s p r ∧ t = r.state ∧ r.events.length ≤ n := by
  induction n generalizing p s r with
  | zero => rw [consume] at run; cases run
  | succ n ih =>
    rw [consume,Runs.request_iff] at run
    obtain ⟨_,answer,a,hostCall,rest⟩ := run
    have hit := query_iff.mp hostCall
    cases move : p.react answer with
    | stop =>
      rw [move] at rest
      cases (Runs.read_iff.mp rest)
      exact ⟨.stop hit move,rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
    | continueAt =>
      rw [move] at rest
      obtain ⟨more,_,steps,finish⟩ := Runs.bind_iff.mp rest
      cases finish
      obtain ⟨tr,eq,bound⟩ := ih steps
      exact ⟨.step hit move tr,eq,Nat.succ_le_succ bound⟩

theorem complete (tr : YieldDelegate.Trace host s p r) (enough : r.events.length ≤ n) :
    Runs (system host) (consume n p) s r r.state := by
  induction tr generalizing n with
  | stop hit move =>
    cases n with
    | zero => cases enough
    | succ =>
      rw [consume]
      refine .request trivial (query_iff.mpr hit) ?_
      rw [move]
      exact .read .done
  | step hit move _ ih =>
    cases n with
    | zero => cases enough
    | succ k =>
      rw [consume]
      refine .request trivial (query_iff.mpr hit) ?_
      rw [move]
      exact Runs.bind_iff.mpr ⟨_,_,ih (Nat.le_of_succ_le_succ enough),.done⟩

theorem budget : Runs (system host) (consume n p) s r t ↔
    YieldDelegate.Trace host s p r ∧ t = r.state ∧ r.events.length ≤ n := by
  refine ⟨sound,?_⟩
  rintro ⟨tr,rfl,ok⟩
  exact complete tr ok

theorem bounded (tr : YieldDelegate.Trace host s p r) : r.events.length ≤ p.height := by
  induction tr with
  | stop => exact Phase.positive _
  | step _ move _ ih => exact Nat.lt_of_le_of_lt ih (Phase.smaller move)

def transact (p : Phase) : Task S (Receipt S) := consume p.height p

theorem transact_iff : Runs (system host) (transact p) s r t ↔
    YieldDelegate.Trace host s p r ∧ t = r.state := by
  rw [transact,budget]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,bounded h.1⟩⟩

end JsProof.JSCert.Registered.Delegation
