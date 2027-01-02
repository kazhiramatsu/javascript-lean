import JModelProxyMutationResponse

/-! The ordinary endpoint first walks the target's prototype chain.
Writable data or a miss re-enters the receiver twice, respecting the
result of the first re-entry. The accessor path bypasses both. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCommit
open Objects (Heap ObjectId Descriptor Key Outcome)
open Objects.Properties (Fields truthy)
open Objects.Proxies (honorsOwn honorsWrite checked)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Mutations (API)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code Select Selects Base Trap Directly Traps through through_iff)
variable {S A : Type} {h u t : Heap S} {api : API S} {i n : Nat}
  {k : Key} {v : V} {fields : Fields}
variable {m : Methods S}
open Objects.Proxies.Forward.Mutations (update writeBase)
open Objects.Arrays.Forward (fresh only)
open Flow.OrdinaryAccess (lookup after_lookup)
open ProxyTransit (call called)

def replace (api : API S) (m : Methods S) (n r : Nat) (k : Key) (v : V) :
    Option Descriptor → Code S Bool
  | none => define api m n k (fresh v) r
  | some (.data _ true ..) => define api m n k (only v) r
  | _ => .done (.normal false)

theorem replace_iff (ok : Models m api) (n r k v d) :
    Implements machine (replace api m n r k v d) (update api n r k v d) := by
  rcases d with _|⟨_|_⟩
  · exact define_iff ok n k (fresh v) r
  · rename_i writable _ _
    cases writable
    · exact Implements.done _
    · exact define_iff ok n k (only v) r
  · exact Implements.done _

def receiver (api : API S) (m : Methods S) (n r : Nat) (k : Key) (v : V) :
    Code S Bool :=
  next (own api m n k r) (replace api m n r k v)

def selected (api : API S) (m : Methods S) (n r : Nat) (k : Key) (v : V) :
    Option Descriptor → Code S Bool
  | none | some (.data _ true ..) => receiver api m n r k v
  | d => Flow.OrdinaryAccess.write (call api.accessors) k v (.object r) d

def commit (api : API S) (m : Methods S) (n r : Nat) (k : Key) (v : V) :
    Base S Bool := fun target => .read fun h =>
  (Flow.OrdinaryAccess.lookup target k h.nodes.length).bind fun hit =>
    selected api m n r k v (hit.map Objects.Found.descriptor)

theorem commit_iff (ok : Models m api) (n r k v) :
    Directly (commit api m n r k v) (writeBase api n r k v) := by
  intro target h out t
  dsimp only [commit,writeBase]
  rw [Runs.read_iff]
  refine after_lookup (k := selected api m n r k v) (f := fun found h =>
    match found with
    | none | some (.data _ true ..) =>
      (Objects.Proxies.Forward.Mutations.own api n k h r).bind fun d =>
        d.bind (update api n r k v)
    | _ => Objects.writeDescriptor api.accessors h k v (.object r) found)
    target k h.nodes.length ?_
  rintro (_|⟨_|_⟩)
  · exact chain (own_iff ok n k r) (replace_iff ok n r k v)
  · rename_i old writable e c
    cases writable
    · exact Flow.OrdinaryAccess.write_iff (called api.accessors) k v (.object r)
        (some (.data old false e c))
    · exact chain (own_iff ok n k r) (replace_iff ok n r k v)
  · exact Flow.OrdinaryAccess.write_iff (called api.accessors) k v (.object r) _

def write (api : API S) (m : Methods S) (n depth r : Nat) (k : Key) (v : V) : Base S Bool :=
  through api.links m.write (commit api m n r k v) (written api r k v) depth

theorem write_iff (ok : Models m api) (n depth r k v i) :
    Implements machine (write api m n depth r k v i)
      (fun h => Objects.Proxies.Forward.Mutations.write api n depth r k v h i) :=
  through_iff ok.write (commit_iff ok n r k v) (written_iff api r k v) _ _ _

end JsProof.JSCert.Registered.ProxyCommit
