import Test262IteratorQuotaCalls

/-! For-of over expected values traverses a freshly allocated, dense
literal. For-of over the helper captures the next method once. It reads
done before value and stops without reading a terminal value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorQuota
open Objects Values
open IteratorPlan (staticRead static_get)
open IteratorTrace (Memory Cell data dispatch Dispatched)
open IteratorResult (doneKey valueKey)
open IteratorLive (expect Expected)
open IteratorConsumer (resume Resumed resumed)
open GeneratorMeta (V guarded)
open Assignment.Closing (Hooks)
open IteratorFrom (ObjectResult)

def observe (ops : Hooks Cell) (id : ObjectId) (h : Memory) (goal : ObjectResult) :
    Option Memory := do
  let out ← resume ops h id .next []
  guard (expect (.fields goal) out)
  return out.2

def Observed (ops : Hooks Cell) (id : ObjectId) (h : Memory) (goal : ObjectResult) (t : Memory) :=
  ∃ v, Resumed ops h id .next (v,t) ∧ Expected (.fields goal) (v,t)

theorem observed {ops id h goal t} (ok : observe ops id h goal = some t) :
    Observed ops id h goal t := by
  obtain ⟨⟨v,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨v,resumed ran,IteratorLive.expected (guarded test)⟩

def each (ops : Hooks Cell) (id : ObjectId) (h : Memory) : List Datum → Option Memory
  | [] => some h
  | v :: vs => do
    let t ← observe ops id h ⟨false,v⟩
    each ops id t vs

inductive Each (ops : Hooks Cell) (id : ObjectId) : Memory → List Datum → Memory → Prop where
  | stop : Each ops id h [] h
  | more : Observed ops id h ⟨false,v⟩ t → Each ops id t vs u → Each ops id h (v :: vs) u

theorem each_ok {ops id h vs u} (ok : each ops id h vs = some u) : Each ops id h vs u := by
  induction vs generalizing h with
  | nil => cases ok; exact .stop
  | cons v vs ih =>
    rw [each] at ok
    obtain ⟨_,call,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (observed call) (ih rest)

def Read (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  ∀ op : Calls Cell, Get op h i k (.object i) h.nodes.length (.normal v,h)

def walk (ops : Hooks Cell) (id : ObjectId) (goal : Datum) : Nat → Memory → Option Memory
  | 0,_ => none
  | fuel+1,h => do
    let (.normal (.object i),t) ← dispatch ops h id .next | none
    guard (!(data t).invalid)
    let .primitive (.flag last) ← staticRead t i doneKey | none
    if last then return t
    guard (decide (staticRead t i valueKey = some (.primitive goal)))
    walk ops id goal fuel t

inductive Walked (ops : Hooks Cell) (id : ObjectId) (goal : Datum) : Memory → Memory → Prop where
  | done : Dispatched ops h id .next (.normal (.object i),t) → (data t).invalid = false →
      Read t i doneKey (.primitive (.flag true)) → Walked ops id goal h t
  | more : Dispatched ops h id .next (.normal (.object i),t) → (data t).invalid = false →
      Read t i doneKey (.primitive (.flag false)) → Read t i valueKey (.primitive goal) →
      Walked ops id goal t u → Walked ops id goal h u

theorem walked {ops id goal n h u} (ok : walk ops id goal n h = some u) :
    Walked ops id goal h u := by
  induction n generalizing h with
  | zero => cases ok
  | succ k ih =>
    rw [walk] at ok
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next eq =>
      cases eq
      obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨tag,done,rest⟩ := Assign.bind_some_iff.mp rest
      have called := IteratorTrace.dispatch_iff.mp ran
      have clean := IteratorTrace.false_of_guard valid
      cases tag with
      | primitive d =>
        cases d with
        | flag b =>
          cases b with
          | true => cases rest; exact .done called clean (static_get done)
          | false =>
            obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
            exact .more called clean (static_get done) (static_get (of_decide_eq_true (guarded read)))
              (ih rest)
        | _ => cases rest
      | _ => cases rest
    · cases rest

def drain (ops : Hooks Cell) (id : ObjectId) (goal : Datum) (h : Memory) : Option Memory := do
  guard (decide (staticRead h id IteratorStream.iteratorKey = some (.object IteratorStream.identityFn)))
  let (.normal (.object j),t) := ops.call IteratorStream.identityFn (.object id) [] h | none
  guard (decide (j = id))
  guard (decide (staticRead t id Keyed.Constructor.nextKey = some (.object IteratorTrace.nextFn)))
  walk ops id goal 14 t

def Drained (ops : Hooks Cell) (id : ObjectId) (goal : Datum) (h u : Memory) :=
  Read h id IteratorStream.iteratorKey (.object IteratorStream.identityFn) ∧ ∃ t,
    ops.call IteratorStream.identityFn (.object id) [] h = (.normal (.object id),t) ∧
    Read t id Keyed.Constructor.nextKey (.object IteratorTrace.nextFn) ∧ Walked ops id goal t u

theorem drained {ops id goal h u} (ok : drain ops id goal h = some u) :
    Drained ops id goal h u := by
  obtain ⟨_,iterator,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next called =>
    obtain ⟨_,equal,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,next,rest⟩ := Assign.bind_some_iff.mp rest
    rw [of_decide_eq_true (guarded equal)] at called
    exact ⟨static_get (of_decide_eq_true (guarded iterator)),_,called,
      static_get (of_decide_eq_true (guarded next)),walked rest⟩
  · cases rest

end JsProof.Test262.IteratorQuota
