import FlowRealm

/-!
A proxy's heap node reserves an address. It never represents the
object's visible properties. Ordinary lookup must yield control at that
address, keeping the original receiver. Walking only the ordinary prefix
also means a proxy behind an own data property is never touched. Address
zero is the realm's immutable Object.prototype identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy

/-- Observing an implementation-specific field stops ordinary search
at the error object. A real proxy interposes for every key. -/
def stops (h : Heap) (i : Nat) (k : Key) := linked h i || diagnostics h i k

theorem regular_lookup {h i} (reg : exotic h i = false) (k : Key) :
    stops h i k = false := by
  unfold exotic at reg
  unfold stops diagnostics
  cases tag : linked h i with
  | true => rw [tag] at reg; cases reg
  | false =>
    cases err : errorAt h i with
    | some => rw [tag,err] at reg; cases reg
    | none => rfl

theorem no_intercept {h : Heap} {i : Nat}
    (empty : (h.extra.proxies.isEmpty && h.extra.errors.isEmpty) = true) :
    exotic h i = false := by
  obtain ⟨p,e⟩ := Bool.and_eq_true _ _ |>.mp empty
  unfold exotic linked link errorAt
  rw [List.isEmpty_iff.mp p,List.isEmpty_iff.mp e]
  rfl

def findParent (h : Heap) (k : Key) : Nat → Option Nat → Option Nat
  | 0,_ | _,none => none
  | n+1,some i =>
    if stops h i k then some i
    else match h.node i with
    | none => none
    | some o =>
      if (o.own k).isSome || o.prototype == some 0 then none
      else findParent h k n o.prototype

/-- There can be no longer acyclic ordinary prefix than the heap.
A miss falls through to ordinary lookup, which blocks on an invalid path.
Only a proxy dispatch can restart a search, via a machine request. -/
def barrier (h : Heap) (i : Nat) (k : Key) : Option Nat :=
  if h.extra.proxies.isEmpty && h.extra.errors.isEmpty then none else findParent h k (h.nodes.length+1) (some i)

def readBarrier (m : Module) (h : Heap) (i : Nat) (k : Key) :=
  if (Module.callableAt m i).isSome then none else barrier h i k

/-- Compact ordinary functions have a virtual Function.prototype.
A callable proxy is always reached through its internal methods. -/
def compactFunction (m : Module) (h : Heap) (i : Nat) : Bool :=
  !exotic h i && (Module.callableIn m h i).isSome

variable {h : Heap} {i : Nat} {k : Key} {o : Objects.Object} {d : Objects.Descriptor}

theorem clear_path (empty : h.extra.proxies = []) (known : h.extra.errors = [])
    (i : Nat) (k : Key) :
    barrier h i k = none := by
  rw [barrier,empty,known]
  rfl

theorem own_path (regular : exotic h i = false) (node : h.node i = some o)
    (field : o.own k = some d) : barrier h i k = none := by
  rw [barrier,findParent,regular_lookup regular,node]
  dsimp only
  rw [field]
  split <;> rfl

theorem root_path (regular : exotic h i = false) (node : h.node i = some o)
    (root : (o.prototype == some 0) = true) (k : Key) : barrier h i k = none := by
  rw [barrier,findParent,regular_lookup regular,node]
  dsimp only
  rw [root,Bool.or_true]
  split <;> rfl

theorem simple_read (plain : barrier h i k = none) (m : Module) :
    readBarrier m h i k = none := by
  rw [readBarrier,plain]
  split <;> rfl

theorem intercepts (active : stops h i k = true) :
    barrier h i k = some i := by
  rw [barrier,findParent,ite_eq_left active]
  split
  · next empty =>
      rw [regular_lookup (no_intercept empty)] at active
      cases active
  · rfl

end JsProof.Flow.Proxy
