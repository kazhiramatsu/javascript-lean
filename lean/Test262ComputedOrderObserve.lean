import Test262ComputedOrderStore

/-!
The ordinary own-key order is filtered by string/symbol identity and enumerability. Each instance expression constructs a new receiver. The assertion domain consists of primitive strings, exact lengths and dense key arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedOrder
open Values (Text Datum Number)
open Objects
open Classes.WithComputed (Prim constantBody putMethod keyOf applyAccess)

open Classes (Store)

def Query.select (o : Object) (q : Query) (k : Key) : Bool :=
  match q,k with
  | .keys,.string _ => (o.own k).any Descriptor.enumerable
  | .names,.string _ | .symbols,.symbol _ => true
  | _,_ => false

def Query.values (o : Object) (q : Query) : List Key :=
  o.ownKeys.filter (q.select o)

theorem Query.includes {o : Object} {q k} :
    k ∈ Query.values o q ↔ (o.own k).isSome = true ∧ Query.select o q k = true :=
  List.mem_filter.trans (and_congr_left' (o.mem_ownKeys k))

theorem Query.ordered (o : Object) (q : Query) :
    (q.values o).Pairwise (fun a b => a.rank ≤ b.rank) :=
  o.ownKeys_sorted.filter _

private theorem select_comm (xs : List Key) (p r : Key → Bool) :
    (xs.filter p).filter r = (xs.filter r).filter p := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases hp : p k <;> cases hr : r k <;>
      simp only [List.filter_cons,hp,hr,Bool.false_eq_true,ite_false,ite_true,ih]

theorem Query.creation (o : Object) (q : Query) (rank : Nat) :
    (q.values o).filter (fun k => decide (k.rank = rank)) =
      (o.creationOrder.filter (fun k => decide (k.rank = rank))).filter (q.select o) := by
  rw [Query.values,select_comm,o.ownKeys_stable rank]

theorem Query.symbol_never_enumerated (o : Object) (id : SymbolId) :
    Key.symbol id ∉ Query.values o .keys := by
  intro member
  have eq := (Query.includes.mp member).2
  cases eq

def Frame.inspect (f : Frame) (h : Store) (q : Query) : Option (List Key) := do
  if f.site = .instance then
    let proto ← Classes.WithComputed.linked h ⟨f.ctor,f.proto,[]⟩
    guard (proto = f.proto)
  let o ← h.node f.target
  pure (q.values o)

def Frame.receiver (f : Frame) (h : Store) : Option (ObjectId × Store) := do
  if f.site = .instance then
    let (.normal (.object proto),next) ←
      applyAccess h f.ctor Classes.WithComputed.prototypeKey .get | none
    pure (next.allocate {prototype := some proto})
  else pure (f.ctor,h)

inductive Answer where
  | text (value : Text)
  | length (value : Nat)
  | array (keys : List Key)
  deriving Repr, DecidableEq

def Probe.expected : Probe → Answer
  | .read _ _ s => .text s
  | .length _ n => .length n
  | .array _ ks => .array ks

def Probe.actual (env : Env) (f : Frame) (h : Store) :
    Probe → Option (Answer × Store)
  | .read name invoke _ => do
    let (receiver,h) ← f.receiver h
    let k ← name.convert env
    let (.normal (.primitive (.text s)),h) ←
      applyAccess h receiver k (if invoke then .invoke else .get) | none
    pure (.text s,h)
  | .length q _ => do
    let keys ← f.inspect h q
    pure (.length keys.length,h)
  | .array q _ => do
    let keys ← f.inspect h q
    pure (.array keys,h)

def validate (env : Env) (f : Frame) (h : Store) : List Probe → Option Store
  | [] => some h
  | a::tail => do
    let (v,h) ← a.actual env f h
    guard (v = a.expected)
    validate env f h tail

inductive Observed (env : Env) (f : Frame) : Store → List Probe → Store → Prop
  | done : Observed env f h [] h
  | step {a : Probe} : a.actual env f h = some (a.expected,next) →
      Observed env f next tail last → Observed env f h (a::tail) last

theorem Observed.replay {env f h xs last} (run : Observed env f h xs last) :
    validate env f h xs = some last := by
  induction run with
  | done => rfl
  | step val _ ih =>
    simp only [validate,val,Option.bind_eq_bind,Option.bind_some]
    simp only [guard,ite_true]
    exact ih

theorem Observed.every {env f h xs last a} (run : Observed env f h xs last)
    (member : a ∈ xs) : ∃ before after, a.actual env f before = some (a.expected,after) := by
  induction run with
  | done => cases member
  | step eq _ ih =>
    cases member with
    | head => exact ⟨_,_,eq⟩
    | tail _ m => exact ih m

theorem validate_all {env f h xs last} (ok : validate env f h xs = some last) :
    Observed env f h xs last := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons a tail ih =>
    cases hit : a.actual env f h with
    | none => rw [validate,hit] at ok; cases ok
    | some result =>
      obtain ⟨v,h'⟩ := result
      simp only [validate,hit,Option.bind_eq_bind,Option.bind_some,guard] at ok
      split at ok
      · rename_i eq
        subst v
        exact .step hit (ih ok)
      · cases ok

end JsProof.Test262.ComputedOrder
