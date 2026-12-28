import Test262KeyedExtrasActions

/-!
The invalid-key check must be a weak-key rejection, before calling the
logger. Arbitrary callback effects on the log, collection or remaining
store cannot affect this result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

structure StoreLog where
  current : State
  log : List Text

abbrev Logger := StoreLog → V → V → List V → Option (Reply × StoreLog)

def methods (logger : Logger) : Keyed.Insert.Methods StoreLog where
  table s := KeyedInsert.table s.current.data
  save s id b xs := {s with current := KeyedRequest.save s.current id b xs}
  reg s := s.current.data.reg
  callable _ f := match f with | .object _ => true | _ => false
  call := logger

def closure (s : StoreLog) : V × StoreLog :=
  let (id,h) := s.current.data.heap.allocate (ObjectBox.functionObject 0)
  (.object id,{s with current := {s.current with data := {s.current.data with heap := h}}})

def prepare (x : String) (s : StoreLog) (e : Leaf) :
    Option (Keyed.Insert.Request × StoreLog) := do
  let i ← KeyedTable.bound s.current.data x
  let site ← KeyedInsert.select s.current.data i .computed
  guard (decide (site.owner = .weakMap))
  let (v,t) ← KeyedRequest.leaf s.current e
  let (fn,u) := closure {s with current := t}
  return (⟨site.owner,.computed,.object i,v,fn⟩,u)

def attempt (x : String) (s : StoreLog) (e : Leaf) : Option StoreLog := do
  let (q,t) ← prepare x s e
  let r ← Keyed.Insert.run (methods fun _ _ _ _ => none) t q
  guard (decide (r.phase = .rejected .weakKey))
  return r.store

def Rejected (x : String) (s : StoreLog) (e : Leaf) (z : StoreLog) :=
  z.log = s.log ∧ ∃ q, prepare x s e = some (q,z) ∧
    ∀ f, Keyed.Insert.Executes (methods f) z q (Keyed.Insert.error z .weakKey)

variable {s z : StoreLog} {e : Leaf} {x : String} {q : Keyed.Insert.Request}

theorem ready (a : prepare x s e = some (q,z)) :
    z.log = s.log ∧ ∃ i site k t, ObjectBox.lookup s.current.data.heap x = some (.object i) ∧
      KeyedInsert.Selected s.current.data i .computed site ∧ site.owner = .weakMap ∧
      KeyedRequest.leaf s.current e = some (k,t) ∧
      q = ⟨site.owner,.computed,.object i,k,(closure {s with current := t}).1⟩ := by
  obtain ⟨_,owner,more⟩ := unpack a
  obtain ⟨_,found,more⟩ := unpack more
  obtain ⟨_,weak,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,key,done⟩ := unpack more
  cases done
  exact ⟨rfl,_,_,_,_,KeyedTable.bound_iff.mp owner,KeyedInsert.select_iff.mp found,
    of_decide_eq_true (guarded weak),key,rfl⟩

theorem early {r : Keyed.Insert.Response StoreLog} {g : Logger}
    (ran : Keyed.Insert.Executes (methods g) s q r)
    (phase : r.phase = .rejected .weakKey) :
    r.store = s ∧ ∀ f, Keyed.Insert.Executes (methods f) s q (Keyed.Insert.error s .weakKey) := by
  cases ran with
  | weakKey target invalid => exact ⟨rfl,fun _ => .weakKey target invalid⟩
  | missing _ _ _ _ action =>
    cases action with
    | direct => cases phase
    | computed _ _ finish => cases finish <;> cases phase
  | _ => cases phase

theorem attempted (a : attempt x s e = some z) : Rejected x s e z := by
  obtain ⟨⟨_,_⟩,before,more⟩ := unpack a
  obtain ⟨_,ran,more⟩ := unpack more
  obtain ⟨_,phase,done⟩ := unpack more
  cases done
  obtain ⟨store,any⟩ := early (Keyed.Insert.run_iff.mp ran) (of_decide_eq_true (guarded phase))
  rw [store]
  exact ⟨(ready before).1,_,before,any⟩
end JsProof.Test262.KeyedExtras
