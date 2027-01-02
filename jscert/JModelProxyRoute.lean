import FlowClassLinearFallback
import FlowClassOrdinaryGet
import ObjectProxyForwardRun

/-! Resolve a proxy chain on the VM with a separately replaceable
GetMethod implementation. Every missed trap recurs on the post-lookup
heap and retains the target selected before that lookup. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransit
open Objects (Heap ObjectId Outcome Key Descriptor)
open Objects.Proxies (Direct Trapped)
open Objects.Proxies.Forward (Endpoint Links Lookup Enabled Reaches Dispatched)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
variable {S A B : Type} {h u t : Heap S} {i : ObjectId} {fuel : Nat}

abbrev Code (S A : Type) := Flow.ObjectEffect.Code S Empty Empty A
abbrev V := Objects.Value
abbrev Select (S : Type) := ObjectId → Code S (Option ObjectId)

def Selects (m : Select S) (lookup : Lookup S) :=
  ∀ id, Implements machine (m id) (fun h => lookup h id)

def route (links : Links S) (m : Select S) : Nat → ObjectId → Code S Endpoint
  | 0,_ => .blocked "proxy depth"
  | n+1,i => .read fun h =>
    match links h i with
    | .ordinary => .done (.normal (.ordinary i))
    | .revoked => .done .typeError
    | .live target owner => next (m owner) fun
      | none => route links m n target
      | some fn => .done (.normal (.trap fn owner target))

variable {links : Links S} {lookup : Lookup S} {m : Select S}

theorem route_iff (ok : Selects m lookup) (links : Links S) (n i) :
    Implements machine (route links m n i)
      (fun h => Objects.Proxies.Forward.route links lookup n h i) := by
  induction n generalizing i with
  | zero => exact Implements.blocked _
  | succ n ih =>
    intro h out t
    dsimp only [route,Objects.Proxies.Forward.route]
    rw [Runs.read_iff]
    cases links h i with
    | ordinary | revoked => exact Implements.done _
    | live target owner =>
      exact @chain S Empty Empty (Option ObjectId) Endpoint machine
        (m owner)
        (fun | none => route links m n target | some fn => .done (.normal (.trap fn owner target)))
        (fun h => lookup h owner)
        (fun answer h => match answer with
          | none => Objects.Proxies.Forward.route links lookup n h target
          | some fn => some (.normal (.trap fn owner target),h))
        (ok owner) (fun | none => ih _ | some _ => Implements.done _) h out t

theorem arrives {answer : Objects.Completion Endpoint} (ok : Selects m lookup) :
    Runs machine (route links m fuel i) h answer t ↔
      ∃ n, n ≤ fuel ∧ Reaches links lookup h i n (answer,t) :=
  (route_iff ok links fuel i).trans Objects.Proxies.Forward.route_iff

theorem sufficient {answer : Objects.Completion Endpoint} (ok : Selects m lookup)
    (ran : Runs machine (route links m fuel i) h answer t) (n : Nat) :
    Runs machine (route links m (fuel+n) i) h answer t := by
  obtain ⟨cost,le,hit⟩ := (arrives ok).mp ran
  exact (arrives ok).mpr ⟨_,Nat.le_trans le (Nat.le_add_right _ _),hit⟩

end JsProof.JSCert.Registered.ProxyTransit
