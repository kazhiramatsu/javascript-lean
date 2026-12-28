import ObjectPrimitivePut
import ObjectCompoundOrder

/-!
ToObject, prototype traversal and strictness form a single assignment. Out-of-domain inputs and exhausted walks are unsupported. A false trap result is visible only in strict mode, and all thrown values preserve their effects in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.PrimitivePut
open Compound (chain Flow chain_iff)
open Proxies (Hooks)
variable {S : Type}

open Compound (setResult)

variable {ops : Hooks S} {call : Calls S} {h h' t u : Heap S} {k : Key} {value receiver : Value}
  {id proto spy handler target f fuel : Nat} {z : Outcome S Bool} {r : Boxing.Realm S}

def store (r : Boxing.Realm S) (ops : Hooks S) (call : Calls S) (h : Heap S)
    (receiver : Value) (k : Key) (value : Value) (fuel : Nat) : Option (Outcome S Bool) :=
  match receiver with
  | .object _ => none
  | _ => chain (Lineage.coerce r h receiver) (fun id t => walk ops call t k value receiver fuel id)

def Stored (r : Boxing.Realm S) (ops : Hooks S) (call : Calls S) (h : Heap S)
    (receiver : Value) (k : Key) (value : Value) (fuel : Nat) (out : Outcome S Bool) :=
  (∀ i, receiver ≠ .object i) ∧
    Flow (Lineage.coerce r h receiver) (fun id t => Walk ops call t k value receiver fuel id) out

theorem store_iff :
    store r ops call h receiver k value fuel = some z ↔
      Stored r ops call h receiver k value fuel z := by
  cases receiver with
  | object i =>
    constructor
    · intro ok;cases ok
    · intro ok;exact (ok.1 i rfl).elim
  | primitive | symbol =>
    exact ⟨fun ok => ⟨(fun _ eq => nomatch eq),(chain_iff (fun _ _ _ => walk_iff)).mp ok⟩,
      fun ok => (chain_iff (fun _ _ _ => walk_iff)).mpr ok.2⟩

def put (strict : Bool) (r : Boxing.Realm S) (ops : Hooks S) (call : Calls S)
    (h : Heap S) (receiver : Value) (k : Key) (value : Value) (fuel : Nat) :=
  (store r ops call h receiver k value fuel).map (setResult strict)

theorem put_iff :
    put strict r ops call h receiver k value fuel = some out ↔
      ∃ z, Stored r ops call h receiver k value fuel z ∧ setResult strict z = out := by
  constructor
  · intro ok
    obtain ⟨z,seen,last⟩ := Assign.map_some ok
    exact ⟨z,store_iff.mp seen,last⟩
  · rintro ⟨_,seen,rfl⟩
    rw [put,store_iff.mpr seen];rfl

theorem Stored.increase (p : Stored r ops call h receiver k value fuel z) {more : Nat}
    (enough : fuel ≤ more) : Stored r ops call h receiver k value more z := by
  refine ⟨p.1,?_⟩
  cases p.2 with
  | failed bad => exact .failed bad
  | thrown bad => exact .thrown bad
  | normal seen path => exact .normal seen (path.increase enough)

theorem Stored.abrupt (p : Stored r ops call h receiver k value fuel (.throwValue e,t))
    (strict : Bool) :
    put strict r ops call h receiver k value fuel = some (.throwValue e,t) :=
  put_iff.mpr ⟨_,p,rfl⟩

theorem Stored.refused (p : Stored r ops call h receiver k value fuel (.normal false,t)) :
    put true r ops call h receiver k value fuel = some (.typeError,t) ∧
    put false r ops call h receiver k value fuel = some (.normal (),t) :=
  ⟨put_iff.mpr ⟨_,p,rfl⟩,put_iff.mpr ⟨_,p,rfl⟩⟩

theorem Stored.accepted (p : Stored r ops call h receiver k value fuel (.normal true,t))
    (strict : Bool) :
    put strict r ops call h receiver k value fuel = some (.normal (),t) :=
  put_iff.mpr ⟨_,p,rfl⟩

theorem trapped {o : Object} (proxy : ops.link h spy = .live target handler)
    (plain : ops.link h target = .ordinary)
    (seen : ops.lookup h handler .write = (.normal (some f),h'))
    (wrote : ops.write h' f handler target k value receiver = (.normal true,t))
    (node : t.node target = some o)
    (valid : Proxies.honorsWrite value (o.own k) = true) :
    Walk ops call h k value receiver (fuel+1) spy (.normal true,t) := by
  apply Walk.live proxy
  rw [trap,seen]
  exact (Proxies.write_success proxy plain seen wrote node call).trans
    (by rw [Proxies.checked,ite_eq_left valid])

theorem trapThrow (proxy : ops.link h spy = .live target handler)
    (plain : ops.link h target = .ordinary)
    (seen : ops.lookup h handler .write = (.normal (some f),h'))
    (thrown : ops.write h' f handler target k value receiver = (.throwValue e,t)) :
    Walk ops call h k value receiver (fuel+1) spy (.throwValue e,t) := by
  apply Walk.live proxy
  rw [trap,seen]
  exact Proxies.write_thrown proxy plain seen thrown call

/-- Neither wrapping nor stepping through ordinary parents can substitute
the receiver that ultimately reaches a trap. -/
theorem forwarded {box parent : Object}
    (primitive : ∀ i, receiver ≠ .object i)
    (wrap : Lineage.coerce r h receiver = some (.normal id,t))
    (ordinary : ops.link t id = .ordinary) (node : t.node id = some box)
    (absent : box.own k = none) (type : box.prototype = some proto)
    (base : ops.link t proto = .ordinary) (parentNode : t.node proto = some parent)
    (missing : parent.own k = none) (next : parent.prototype = some spy)
    (intercept : Walk ops call t k value receiver fuel spy z) :
    Stored r ops call h receiver k value (fuel+2) z :=
  ⟨primitive,.normal wrap (.forward ordinary node absent type
    (.forward base parentNode missing next intercept))⟩

end JsProof.Objects.PrimitivePut
