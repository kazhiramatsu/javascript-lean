import FlowAsyncIteratorMapCallback

/-! A wrapped value from a native async iterator may be a promise
object. With no mapper the captured object is written as the value,
without creating another await point for it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorMapComposition
open AsyncIteratorMap
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)

def mapValue (dst k n : Nat) (x : Async.Value) : Action :=
  insist (decide (x = scalar n)) <| .read fun s =>
    match (state s).mapper with
    | .absent => write dst k (ArrayFrom.index n)
    | .thenable _ => capture dst k n
    | .index isAsync =>
      fetch (multiply n k x) fun y =>
        if isAsync then adopt dst k y else schedule dst (.projected k y) y

theorem mapValue_eq (s : World) (dst k n : Nat) (x : Async.Value) :
    store (mapValue dst k n x) s = AsyncIteratorMap.apply s dst k n x := by
  rw [mapValue,store_test,store_read,AsyncIteratorMap.apply]
  apply continue_eq; intro
  cases (state s).mapper with
  | absent => exact write_eq _ _ _ _
  | thenable => exact capture_eq _ _ _ _
  | index b =>
    dsimp only
    apply store_lookup; intro y
    cases b with
    | true => exact adopt_eq _ _ _ _
    | false => exact schedule_eq _ _ _ _

def insert (dst k : Nat) : Action :=
  .read fun s =>
    match (state s).mapper with
    | .absent =>
      match (state s).saved with
      | some id =>
        match s.tasks.lookup id with
        | some (.settled (.fulfilled (.object 0))) => write dst k (.object prom)
        | _ => .blocked "lost saved promise"
      | _ => .blocked "no saved promise"
    | _ => .blocked "unexpected mapper"

theorem insert_eq (s : World) (dst k : Nat) :
    store (insert dst k) s = AsyncIteratorMap.insert s dst k := by
  rw [insert,store_read,AsyncIteratorMap.insert]
  cases (state s).mapper <;> try rfl
  dsimp only
  cases (state s).saved with
  | none => rfl
  | some id =>
    dsimp only
    cases s.tasks.lookup id with
    | none => rfl
    | some cell =>
      cases cell <;> try rfl
      rename_i out
      cases out <;> try rfl
      rename_i v
      cases v <;> try rfl
      rename_i i
      cases i with
      | zero => exact write_eq _ _ _ _
      | succ => rfl

def respond (src dst k : Nat) (out : Async.Outcome) : Action :=
  .read fun s => fetch (s.answer src out) fun
    | .item _ true => finish dst k
    | .item (.num n) false => mapValue dst k n (scalar n)
    | .item .saved false => insert dst k
    | _ => .blocked "unexpected iterator result"

theorem respond_eq (s : World) (src dst k : Nat) (out : Async.Outcome) :
    store (respond src dst k out) s = AsyncIteratorMap.respond s src dst k out := by
  rw [respond,store_read,AsyncIteratorMap.respond]
  apply store_lookup; intro reply
  cases reply with
  | reject => rfl
  | item x done =>
    cases done with
    | true =>
      dsimp only
      rw [ite_eq_left rfl,finish_eq]
    | false =>
      cases x with
      | num => exact mapValue_eq _ _ _ _ _
      | saved => exact insert_eq _ _ _
      | _ => rfl

end JsProof.Test262.AsyncIteratorMapComposition
