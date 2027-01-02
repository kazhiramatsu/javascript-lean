import FlowArrayFromSuccess
import FlowIndexedRead
import Test262IteratorMap

/-! Every assertion starts at a binding or literal and follows data
properties in the actual heap. Reject global property projections and
accessor calls. The left side must resolve before reading the right. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMapComposition
open Flow.Linear (Code effect machine fetch require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open IteratorMap
open GeneratorMeta (V)
variable {p : IteratorMap.Program} {m : Bool} {b : Body} {h t : Memory} {xs : List Check}
  {i : ObjectId} {v w : V}

def fields : V → List Key → Code Memory V
  | x,[] => .done x
  | .object id,k::ks => Flow.Linear.insist (id != Id.global) <|
    (Flow.IndexedRead.read id k).bind fun y => fields y ks
  | _,_ => .blocked "field base is not an object"

theorem fields_effect (h : Memory) (x : V) (ks : List Key) :
    effect (fields x ks) h = (project h x ks).map (fun y => (y,h)) := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    cases x with
    | object id =>
      rw [fields,Flow.Linear.test,project]
      cases (guard (id != Id.global) : Option Unit) with
      | none => rfl
      | some =>
        dsimp only [Bind.bind,Option.bind]
        rw [sequence,Flow.IndexedRead.read_effect]
        cases Objects.Iteration.Indexed.read h id k with
        | none => rfl
        | some val => exact ih val
    | _ => rfl

def read (m : Bool) (b : Body) (i : ObjectId) (path : IteratorMap.Path) :
    Code Memory V :=
  .read fun h =>
    fetch (View.resolve ⟨m,b,i,h⟩ path.root) fun x => fields x path.fields

theorem read_iff {path : IteratorMap.Path} :
    Runs machine (read m b i path) h v t ↔ View.read ⟨m,b,i,h⟩ path = some v ∧ h = t := by
  rw [Flow.Linear.runs_iff,read,effect,Flow.Linear.lookup,View.read]
  cases View.resolve ⟨m,b,i,h⟩ path.root with
  | none => exact ⟨fun e => (nomatch e),fun e => (nomatch e.1)⟩
  | some x =>
    dsimp only [Bind.bind,Option.bind]
    rw [fields_effect]
    cases project h x path.fields with
    | none => exact ⟨fun e => (nomatch e),fun e => (nomatch e.1)⟩
    | some y => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

def test (m : Bool) (b : Body) (i : ObjectId) (a : Check) : Code Memory Unit :=
  (read m b i a.left).bind fun left =>
  (read m b i a.right).bind fun right =>
    require (right = left) (.done ())

theorem test_iff {a : Check} :
    Runs machine (test m b i a) h () t ↔
      (∃ v, View.read ⟨m,b,i,h⟩ a.left = some v ∧ View.read ⟨m,b,i,h⟩ a.right = some v) ∧
      h = t := by
  rw [test,Runs.bind_iff]
  constructor
  · rintro ⟨x,mid,start,rest⟩
    obtain ⟨left,rfl⟩ := read_iff.mp start
    obtain ⟨y,u,second,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨right,rfl⟩ := read_iff.mp second
    obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp last
    cases done
    exact ⟨⟨_,left,right⟩,rfl⟩
  · rintro ⟨⟨v,left,right⟩,rfl⟩
    exact ⟨v,h,read_iff.mpr ⟨left,rfl⟩,Runs.bind_iff.mpr
      ⟨v,h,read_iff.mpr ⟨right,rfl⟩,Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩⟩

end JsProof.Test262.IteratorMapComposition
