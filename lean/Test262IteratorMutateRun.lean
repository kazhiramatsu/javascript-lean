import Test262IteratorMutateCounter

/-!
Bind the actual top-level var, the source and the separate control
array to distinct objects. Only the custom iterator with a throwing next
admits an exception, and only a fresh Test262Error from that step.
A successful custom iterator must also show the terminal getter write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMutate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorCells (Elements PropertiesList Observation Memory State)
open IteratorCells.Read (binding value declaration Atoms pairs)
open IteratorBuild.Read (small equal expected)
open IteratorMap.Read (copy)
open IteratorCells (realm plain literal fields sized layout)
open Compound.ArithmeticNumber (sum product quotient)
open IteratorCells.Id (source control global mapFn)


def initial : Program → Memory
  | .counter xs .. => loadCounter xs
  | .added n fields xs => realm (sized n fields) (literal xs) plain (globalObject (some n)) plain {}
  | .deleted xs ys .. => realm (literal ys) (literal xs) (literal []) (globalObject none) plain {}
  | .updated xs .. | .identity xs .. =>
      realm (literal xs) plain plain (globalObject none) plain {}

def Program.context (p : Program) : ArrayFrom.Context :=
  match p with
  | .counter _ _ _ failNext => IteratorCells.context source (!failNext)
  | _ => {IteratorCells.context source false (.object mapFn) with thisArg:=p.self}

def Program.ops (p : Program) : ArrayFrom.Ops State :=
  match p with
  | .counter _ n base failNext => counterOps n base failNext
  | _ => IteratorCells.ops (callMap p) false

def copyRun (p : Program) := ArrayFrom.run p.context p.ops 56 (initial p) .start

def sameLength (h : Memory) (i j : ObjectId) : Bool :=
  match Indexed.read h i lengthKey with
  | none => false
  | some x => decide (Indexed.read h j lengthKey = some x)

def allValues (h : Memory) (i : ObjectId) (n : Nat) (v : Datum) :=
  decide (n ≤ 10) &&
    IteratorCells.everyIndex (fun k => IteratorCells.sameAt h i (k,v)) n

def constant (h : Memory) (i : ObjectId) (v : Datum) : Bool :=
  match Indexed.size h i with
  | none => false
  | some n => allValues h i n v

def halved (h : Memory) (i : ObjectId) (v : Datum) : Bool :=
  let checked : Option Bool := do
    let .primitive (.number n) ← Indexed.read h control lengthKey | none
    let half ← quotient n (.ofNat 2)
    guard (IteratorCells.sameLength h i (.number half))
    return allValues h i (← Arrays.asLength half) v
  checked.getD false

def iteratorId (xs : Elements) := (loadCounter xs).nodes.length + 1

def cursor (h : Memory) (xs : Elements) (n : Nat) (done : Bool) : Bool :=
  decide (Indexed.read h (iteratorId xs) index = some (ArrayFrom.index n) ∧
    Indexed.read h (iteratorId xs) finished = some (flag done))

def observed (h : Memory) (i : ObjectId) : Program → Bool
  | .added .. => sameLength h i control && IteratorCells.loop h i control i
  | .deleted _ _ _ expected => halved h i expected
  | .updated _ _ _ expected => sameLength h i source && constant h i expected
  | .identity _ xs => sameLength h i source && xs.all (IteratorCells.sameAt h i)
  | .counter xs n _ false => cursor h xs (n+1) true && IteratorCells.loop h i control i
  | .counter _ _ _ true => false

def thrown (h : Memory) (error : V) : Program → Bool
  | .counter xs _ _ true =>
    match h.extra.error with
    | some j => cursor h xs 0 false &&
        decide (error = .object j ∧ h.node j = some {prototype:=some IteratorCells.Id.errorProto})
    | none => false
  | _ => false

def acceptedResult (p : Program) (out : IteratorCells.End) : Bool :=
  !out.heap.extra.bad && match out.phase,out.status with
    | .complete,.normal (.object i) => observed out.heap i p
    | .pull .advance,.throwValue e => thrown out.heap e p
    | _,_ => false

theorem checked_constant {h i n v} (ok : allValues h i n v = true) :
    ∀ k, k < n → Indexed.read h i (indexKey k) = some (.primitive v) := by
  rw [allValues,Bool.and_eq_true] at ok
  exact fun k lt => of_decide_eq_true (IteratorCells.everyIndex_ok ok.2 k lt)

theorem stopped {h i xs n base}
    (ok : observed h i (.counter xs n base false) = true) :
    Indexed.read h (iteratorId xs) index = some (ArrayFrom.index (n+1)) ∧
    Indexed.read h (iteratorId xs) finished = some (flag true) := by
  rw [observed,Bool.and_eq_true] at ok
  exact of_decide_eq_true ok.1

theorem not_started {h e xs n base}
    (ok : thrown h e (.counter xs n base true) = true) :
    Indexed.read h (iteratorId xs) index = some (ArrayFrom.index 0) ∧
    Indexed.read h (iteratorId xs) finished = some (flag false) := by
  rw [thrown] at ok
  cases error : h.extra.error with
  | none => rw [error] at ok;cases ok
  | some =>
    rw [error] at ok
    dsimp only at ok
    rw [Bool.and_eq_true] at ok
    exact of_decide_eq_true ok.1
end JsProof.Test262.IteratorMutate
