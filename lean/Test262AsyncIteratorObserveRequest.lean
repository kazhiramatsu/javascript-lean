import Test262AsyncIteratorObserveAcquire

/-!
Sync generators advertised under @@asyncIterator hand their raw
result to Await. A sync iterator in the fallback position instead
assembles an Async-from-Sync continuation for every result. A true
async generator already awaited its yielded value before settlement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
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
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

structure Ready extends AsyncIteratorCopy.InputState where
  target : Nat
  way : Route

def Subject.prepare (s : Subject) : Option Ready := do
  let initial := s.initial
  let (way,t) ← select s initial.heap
  let (.normal i,u) ← IteratorCells.arrayTarget t way.size | none
  return ⟨{initial with heap:=u},i,way⟩

theorem destination {s : Subject} {r} (ok : s.prepare = some r) :
    ∃ h arr, select s s.initial.heap = some (r.way,h) ∧ h.node r.target = none ∧
      Arrays.Constructs (some arrayProto) (ArrayFrom.args r.way.size) (some arr) ∧
      r.heap.node r.target = some arr ∧ r.promises = s.initial.promises := by
  obtain ⟨⟨way,t⟩,picked,ok⟩ := unpack ok
  obtain ⟨⟨built,u⟩,made,ok⟩ := unpack ok
  cases built with
  | normal i =>
    cases ok
    obtain ⟨built,fresh,found,_⟩ := IteratorCells.array_created made
    exact ⟨_,_,picked,fresh,built,found,rfl⟩
  | _ => cases ok

def response (direct : Bool) (g : Producer) (step : AsyncFromSync.Step) : AsyncFromSync.Step :=
  if direct then
    if g.isAsync then step else ⟨[],step.result⟩
  else
    match step.result with
    | .item x done => AsyncIteratorCopy.plan ⟨x,!done && g.promised⟩ done
    | .reject _ => step

theorem returned (direct : Bool) (g : Producer) (step : AsyncFromSync.Step) :
    (response direct g step).result = step.result := by
  cases direct with
  | true => unfold response;cases g.isAsync <;> rfl
  | false =>
    cases step with
    | mk events r =>
      cases r with
      | item x d =>
        change (AsyncIteratorCopy.plan ⟨x,!d && g.promised⟩ d).result = _
        rw [AsyncIteratorCopy.events]
      | reject => rfl

theorem distinct_waits (v : Payload) (g : Producer)
    (synchronous : g.isAsync = false) (promise : g.promised = true) :
    (response true {g with promised:=false} (AsyncIteratorMap.emit false v false)).events = [] ∧
    (response false g (AsyncIteratorMap.emit false v false)).events =
      [.call request,.readDone,.readValue,.promiseResolve (.fulfilled v),
       .pause (.wrapper (.item v false))] := by
  unfold response
  dsimp only
  rw [synchronous]
  change [] = ([] : List AsyncFromSync.Event) ∧
    (AsyncIteratorCopy.plan ⟨v,!false && g.promised⟩ false).events = _
  rw [promise,AsyncIteratorCopy.events]
  exact ⟨rfl,rfl⟩

def loop (g : Producer) (c : Cursor) : Loop := ⟨g.isAsync,g.count,g.factor,c⟩

def step (direct : Bool) (g : Producer) (c : Cursor) (phase : AsyncFromSync.Phase) :
    Option (AsyncFromSync.Step × Cursor) := do
  guard (decide (phase = c.phase))
  guard (!direct || g.isAsync || !g.promised)
  let (answer,u) ← (loop g c).advance
  return (response direct g answer,u.cursor)

theorem uncopied (g : Producer) (plain : g.isAsync = false) (promised : g.promised = true)
    (c : Cursor) (phase : AsyncFromSync.Phase) : step true g c phase = none := by
  unfold step;rw [plain,promised]
  by_cases eq : phase = c.phase
  · rw [decide_eq_true eq];rfl
  · rw [decide_eq_false eq];rfl

theorem advanced {a g c phase out t} (ok : step a g c phase = some (out,t)) :
    phase = c.phase ∧ ∃ i, c.index = some i ∧ i ≤ 2^53 ∧ g.count ≤ 2^53 ∧
    ((i < g.count ∧ t = .pausedAt i ∧ out.result = .item (.num (i*g.factor)) false ∧
      t.index = some (i+1) ∧
      (Number.ofNat (i*g.factor)).finiteUnits = some (false,(i*g.factor)*2^1074)) ∨
     (g.count ≤ i ∧ t = .exhausted ∧ out.result = .item .undef true ∧ t.index = none)) := by
  obtain ⟨_,same,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨answer,u⟩,run,ok⟩ := unpack ok
  cases ok
  obtain ⟨i,index,small,count,result⟩ := AsyncIteratorMap.Loop.transition run
  refine ⟨of_decide_eq_true (guarded same),i,index,small,count,?_⟩
  cases result with
  | inl intro =>
    obtain ⟨lt,rfl,rfl,advance,exactNumber⟩ := intro
    exact .inl ⟨lt,rfl,(returned _ _ _).trans (AsyncIteratorMap.emitted _ _ _),advance,exactNumber⟩
  | inr intro =>
    obtain ⟨le,rfl,rfl,stopped⟩ := intro
    exact .inr ⟨le,rfl,(returned _ _ _).trans (AsyncIteratorMap.emitted _ _ _),stopped⟩
end JsProof.Test262.AsyncIteratorObserve
