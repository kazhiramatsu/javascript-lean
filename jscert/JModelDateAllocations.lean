import JModelDateSeries

/-!
A failed call still allocates a TypeError. A receiver expression can
also allocate one object. Count these effects independently of the
setter conversion counter, which remains unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateGate
open Test262 Test262.DateBrand
open Objects Objects.Dates
open DateRealm (Realm Live)
open GeneratorMeta (V key str)
open Flow (Plan Runs System)

variable {Q R : Type} {sys : System Store Q R}
  {w t : Store} {r : Realm} {m : Method} {v : V}
  {strict : Bool} {seed : SymbolId} {args : List V}

def units : Receiver → Nat
  | .plain | .array => 2
  | .scalar _ | .saved => 1

def cost : List Receiver → Nat
  | [] => 0
  | x::xs => units x + cost xs

theorem additive (xs ys : List Receiver) : cost (xs ++ ys) = cost xs + cost ys := by
  induction xs with
  | nil => rw [List.nil_append,cost,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,cost,cost,ih,Nat.add_assoc]

theorem allocated_length (w : Store) (o : Object) :
    (w.push o none).heap.nodes.length = w.heap.nodes.length + 1 :=
  List.length_append

theorem call_length {u : Store} {x : Receiver} {self : V}
    (eval : Evaluated r w v x self u) (err : DateRealm.Caught r u t) :
    t.heap.nodes.length = w.heap.nodes.length + units x := by
  obtain ⟨_,eq,_⟩ := err
  cases eq
  rw [allocated_length]
  cases eval with
  | scalar | saved => rfl
  | plain | array => rw [allocated_length]; rfl

theorem total {xs : List Receiver} (run : Attempts r m v args w xs t) :
    t.heap.nodes.length = w.heap.nodes.length + cost xs := by
  induction run with
  | nil => rfl
  | next _ eval _ _ caught _ ih =>
    rw [ih,call_length eval caught,cost,Nat.add_assoc]

end JsProof.JSCert.Registered.DateGate
