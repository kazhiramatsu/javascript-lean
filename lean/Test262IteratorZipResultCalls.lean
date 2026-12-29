import Test262IteratorZipResultSyntax

/-!
The template operands are already strings. In particular, getting
done never gets value as a side effect. Dormant accessors on the
return record are distinct from getters on a next result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod arrayConstructor)

def next (h : Memory) (id : ObjectId) : Option (ObjectId × Memory) := do
  guard (Indexed.read h id nextKey = some (.object cursorNext))
  let c ← findId id (data h).cursors
  let (pair,w) ← Indexed.next indexed ⟨h,c⟩
  return (pair,save w.heap {data w.heap with cursors := (id,w.cursor)::(data w.heap).cursors})

theorem next_step {h id pair t} (ok : next h id = some (pair,t)) :
    ∃ c w, findId id (data h).cursors = some c ∧ Indexed.Step indexed ⟨h,c⟩ (pair,w) ∧
      (data t).cursors = (id,w.cursor)::(data w.heap).cursors := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨c,haveCursor,ok⟩ := unpack ok
  obtain ⟨⟨i,w⟩,ran,eq⟩ := unpack ok
  cases eq
  exact ⟨_,_,haveCursor,Indexed.step_iff.mp ran,rfl⟩

def tag (name : Text) (before after : String) : Text := ascii before ++ name ++ ascii after

def readKey (done : Bool) := if done then IteratorResult.doneKey else IteratorResult.valueKey
def readTag (name : Text) (done : Bool) :=
  tag name "get " (if done then ".result.done" else ".result.value")

def invoke (h : Memory) (name : Text) : Function → Option (V × Memory)
  | .advance i => do
    let (pair,t) ← next (log h (tag name "call " " next")) i
    let (id,u) := wrapper t name (some pair)
    return (.object id,u)
  | .leave =>
    let (id,u) := wrapper (log h (tag name "call " " return")) name none
    some (.object id,u)
  | .read none _ => none
  | .read (some pair) done => do
    let u := log h (readTag name done)
    return (← Indexed.read u pair (readKey done),u)

theorem unbound_pair (h name done) :
    invoke h name (.read none done) = none := rfl

theorem read_result {h name pair done v t}
    (ok : invoke h name (.read (some pair) done) = some (v,t)) :
    t = log h (readTag name done) ∧ ∀ call, Get call t pair (readKey done)
      (.object pair) t.nodes.length (.normal v,t) := by
  obtain ⟨v,read,eq⟩ := unpack ok
  cases eq
  exact ⟨rfl,Indexed.get_data read⟩

def apply (h : Memory) (f self : ObjectId) : Option (V × Memory) := do
  if f = valuesId then
    let (id,u) := cursor h self
    return (.object id,u)
  if f = cursorNext then
    let (id,u) ← next h self
    return (.object id,u)
  let b ← findId f (data h).closures
  guard (b.self = self)
  invoke h b.name b.role

def dispatch (h : Memory) (f : ObjectId) : V → List V → Answer
  | .object self,[] =>
    match apply h f self with
    | none => stuck h
    | some (v,t) => (.normal v,t)
  | _,_ => stuck h

def hooks : Hooks (Helper.Cell State) where
  call f self args h := dispatch h f self args
  callable h i := i == valuesId || i == cursorNext || (findId i (data h).closures).isSome

theorem guarded_calls {h f self args v t} (normal : hooks.call f self args h = (.normal v,t)) :
    args = [] ∧ ∃ i, self = .object i ∧ apply h f i = some (v,t) := by
  cases self <;> cases args <;> try cases normal
  rename_i id
  cases ran : apply h f id with
  | none => change dispatch h f (.object id) [] = _ at normal;rw [dispatch,ran] at normal;cases normal
  | some hit =>
    obtain ⟨x,s⟩ := hit
    change dispatch h f (.object id) [] = _ at normal
    rw [dispatch,ran] at normal
    cases normal
    exact ⟨rfl,id,rfl,ran⟩

theorem return_access_rejected {h f owner name done}
    (notValues : f ≠ valuesId) (notNext : f ≠ cursorNext)
    (returned : findId f (data h).closures = some ⟨owner,name,.read none done⟩)
    (self : ObjectId) :
    (data (hooks.call f (.object self) [] h).2).invalid = true := by
  have failed : apply h f self = none := by
    rw [apply,ite_eq_right notValues,ite_eq_right notNext,returned]
    change (guard (owner = self) >>= fun _ => invoke h name (.read none done)) = none
    unfold invoke
    cases (guard (owner = self) : Option Unit) <;> rfl
  change (data (dispatch h f (.object self) []).2).invalid = true
  rw [dispatch,failed]
  rfl

end JsProof.Test262.IteratorZipResult
