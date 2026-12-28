import Test262AsyncIteratorIsolationPatch

/-!
The intercepted names do not participate in iterator selection.
Read the actual symbol keys on the fresh input and verify the
indexed branch of the original array-from-async operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorIsolation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (World Ready Route Handler getV delivered success start listen check)
open AsyncIteratorCopy.Read (Parts)
open IteratorCells.Id (global expected repeated throwFn)

open AsyncIteratorCopy (route)

def Program.input (p : Program) := p.site.input (fieldObject p.length p.elements)

def Program.prepare (p : Program) : Option Ready := do
  let h ← p.site.install
  let (id,t) := h.allocate p.input
  let (.indexed i n,u) ← route (.object id) t | none
  guard (decide (id = i ∧ n = p.length))
  let (.normal dst,w) ← IteratorCells.arrayTarget u (some n) | none
  return ⟨⟨w,[]⟩,.indexed i n,dst⟩

theorem selected {id h i n t}
    (ok : route (.object id) h = some (.indexed i n,t)) :
    (∀ call, Get call h id asyncKey (.object id) h.nodes.length (.normal .undef,h)) ∧
    (∀ call, Get call h id iteratorKey (.object id) h.nodes.length (.normal .undef,h)) ∧
    id = i ∧ ArrayFrom.lengthOf (IteratorCells.hooks IteratorCells.invoke) h i =
      some (.normal n,t) := by
  obtain ⟨⟨x,u⟩,got,ok⟩ := unpack ok
  cases x with
  | primitive d =>
    cases d with
    | undef =>
      obtain ⟨j,first,getAsync⟩ := AsyncIteratorCopy.getV_read got
      cases first
      obtain ⟨⟨y,v⟩,second,ok⟩ := unpack ok
      obtain ⟨j,again,getSync⟩ := AsyncIteratorCopy.getV_read second
      cases again
      cases y with
      | primitive d =>
        cases d with
        | undef =>
          obtain ⟨⟨j,w⟩,boxed,ok⟩ := unpack ok
          cases boxed
          obtain ⟨⟨out,z⟩,size,ok⟩ := unpack ok
          cases out with
          | normal len => cases ok;exact ⟨getAsync,getSync,rfl,size⟩
          | _ => cases ok
        | _ => cases ok
      | object =>
        obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
        obtain ⟨v,_,ok⟩ := unpack ok
        cases v with
        | object => obtain ⟨_,_,ok⟩ := unpack ok;cases ok
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

theorem prepared {p : Program} {r} (ok : p.prepare = some r) :
    ∃ h id t u arr, p.site.install = some h ∧ h.allocate p.input = (id,t) ∧
      route (.object id) t = some (.indexed id p.length,u) ∧
      r.route = .indexed id p.length ∧
      Arrays.Constructs (some arrayProto) (ArrayFrom.args (some p.length)) (some arr) ∧
      u.node r.target = none ∧ r.heap.node r.target = some arr := by
  obtain ⟨h,installed,ok⟩ := unpack ok
  obtain ⟨⟨path,u⟩,chosen,ok⟩ := unpack ok
  cases path with
  | indexed i n =>
    obtain ⟨_,correct,ok⟩ := unpack ok
    obtain ⟨⟨out,w⟩,created,ok⟩ := unpack ok
    cases out with
    | normal dst =>
      cases ok
      obtain ⟨id,length⟩ := of_decide_eq_true (guarded correct)
      subst i;subst n
      obtain ⟨made,fresh,found,_⟩ := IteratorCells.array_created created
      exact ⟨h,_,_,_,_,installed,rfl,chosen,rfl,made,fresh,found⟩
    | _ => cases ok
  | sync => cases ok

def untouched (site : Site) (h : Memory) : Bool :=
  match site with
  | .symbols .. => h.extra.active.isNone
  | .next =>
    match h.extra.active with
    | some (_, .array ⟨some id,.value,i⟩) => decide (id = source ∧ i = 0)
    | _ => false

theorem frozen {h} (ok : untouched .next h = true) :
    ∃ id, h.extra.active = some (id,.array ⟨some source,.value,0⟩) := by
  dsimp only [untouched] at ok
  split at ok
  · next id a k seen =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    exact ⟨_,seen⟩
  · cases ok
end JsProof.Test262.AsyncIteratorIsolation
