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

def findParent (h : Heap) (k : Key) : Nat → Option Nat → Option Nat
  | 0,_ | _,none => none
  | n+1,some i =>
    if exotic h i then some i
    else match h.node i with
    | none => none
    | some o =>
      if (o.own k).isSome || o.prototype == some 0 then none
      else findParent h k n o.prototype

/-- There can be no longer acyclic ordinary prefix than the heap.
A miss falls through to ordinary lookup, which blocks on an invalid path.
Only a proxy dispatch can restart a search, via a machine request. -/
def barrier (h : Heap) (i : Nat) (k : Key) : Option Nat :=
  if h.extra.proxies.isEmpty then none else findParent h k (h.nodes.length+1) (some i)

def readBarrier (m : Module) (h : Heap) (i : Nat) (k : Key) :=
  if (Module.callableAt m i).isSome then none else barrier h i k

/-- Compact ordinary functions have a virtual Function.prototype.
A callable proxy is always reached through its internal methods. -/
def compactFunction (m : Module) (h : Heap) (i : Nat) : Bool :=
  !exotic h i && (Module.callableIn m h i).isSome

variable {h : Heap} {i : Nat} {k : Key} {o : Objects.Object} {d : Objects.Descriptor}

theorem clear_path (empty : h.extra.proxies = []) (i : Nat) (k : Key) :
    barrier h i k = none := by
  rw [barrier,empty]
  rfl

theorem own_path (regular : exotic h i = false) (node : h.node i = some o)
    (field : o.own k = some d) : barrier h i k = none := by
  rw [barrier,findParent,regular,node]
  dsimp only
  rw [field]
  split <;> rfl

theorem root_path (regular : exotic h i = false) (node : h.node i = some o)
    (root : (o.prototype == some 0) = true) (k : Key) : barrier h i k = none := by
  rw [barrier,findParent,regular,node]
  dsimp only
  rw [root,Bool.or_true]
  split <;> rfl

theorem simple_read (plain : barrier h i k = none) (m : Module) :
    readBarrier m h i k = none := by
  rw [readBarrier,plain]
  split <;> rfl

theorem intercepts (active : exotic h i = true) (k : Key) :
    barrier h i k = some i := by
  rw [barrier,findParent,ite_eq_left active]
  split
  · next empty =>
      unfold exotic link at active
      rw [List.isEmpty_iff.mp empty] at active
      cases active
  · rfl

end JsProof.Flow.Proxy
