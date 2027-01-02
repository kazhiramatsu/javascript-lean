import JModelProxyMethod

/-! Fallback-only clients cannot turn a selected unsupported trap
into an ordinary get. The endpoint theorem exposes the object used
by the ordinary operation and the heap produced by the route. -/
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
variable {links : Links S} {lookup : Lookup S} {m : Select S}
open Test262.ProxyForward (links readThrough)

def reject : Trap S A := fun _ _ _ => .blocked "unexpected active trap"

def plain (path : Links S) (m : Select S) (p : Base S A) (n : Nat) :
    Base S A := through path m p reject n

theorem plain_iff {p : Base S A} {op : Direct S A} (ok : Selects m lookup)
    (impl : Directly p op) (path n i) :
    Implements machine (plain path m p n i)
      (fun h => Objects.Proxies.Forward.through path lookup op (fun _ _ _ _ => none) n h i) :=
  through_iff ok impl (fun _ _ _ => Implements.blocked _) path n i

theorem ordinary_only {p : Base S A} {a : A} {path : Links S} :
    Runs machine (plain path m p fuel i) h (.normal a) t ↔
      ∃ j u, Runs machine (route path m fuel i) h (.normal (.ordinary j)) u ∧
        Runs machine (p j) u (.normal a) t := by
  rw [plain,normal]
  constructor
  · rintro ⟨ep,u,seen,run⟩
    cases ep with
    | ordinary j => exact ⟨j,u,seen,run⟩
    | trap => cases run
  · rintro ⟨j,u,seen,run⟩
    exact ⟨.ordinary j,u,seen,run⟩

def readPlain (k : Key) (r : V) (call : Objects.Calls S) : Base S V :=
  plain Test262.ProxyForward.links (named "get") (get call k r) 3

theorem read_plain (k r) (call : Objects.Calls S) (i) :
    Implements machine (readPlain k r call i) (fun h => readThrough k r call h i) :=
  plain_iff (op := Test262.ProxyForward.ordinaryRead k r call)
    (names _) (get_iff call k r) _ _ _

def successes (p : Code S A) : Flow.Linear.Code (Heap S) A :=
  p.bind fun
    | .normal a => .done a
    | _ => .blocked "abrupt completion during observation"

theorem succeeded {p : Code S A} {a : A} :
    Runs machine (successes p) h a t ↔ Runs machine p h (.normal a) t := by
  rw [successes,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,hit,done⟩
    cases out with
    | normal y => cases done; exact hit
    | _ => cases done
  · exact fun hit => ⟨_,_,hit,.done⟩

end JsProof.JSCert.Registered.ProxyTransit
