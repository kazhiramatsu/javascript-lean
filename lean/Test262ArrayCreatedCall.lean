import Test262ArrayCreatedObserve

/-!
Prepare the literal or ordinary receiver. Both methods use the
array species operation and the same fresh indexed property rule.
A constructor returned by the predicate has a separate identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCreated
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open Compound.ArithmeticNumber (sum product quotient remainder)
def Input.size : Input → Nat
  | .ordinary n _ => n
  | .items xs => xs.length

def Input.object : Input → Object
  | .ordinary n fields => IteratorCells.sized n fields
  | .items xs => literal xs

def Input.direct : Input → Bool
  | .ordinary .. => false
  | .items _ => true

def Program.initial (p : Program) :=
  let env := ArrayZero.environment (ArrayZero.arrayObject p.method) p.input.object plain plain
  let o := ArrayZero.rootObject.put (key "hasOwnProperty")
    (.data (.object ArrayHolder.ownId) true false true)
  ((env.setNode root o).allocate plain).2

def modulo (x : V) (n : Nat) : Option (Number × Bool) := do
  let .primitive (.number v) := x | none
  let r ← remainder v (.ofNat n)
  return (v,(Datum.number r).truth)

def response (h : Memory) (x : V) : Response → Option Reply
  | .constant v => some (.normal (.primitive v),h)
  | .array n => do
    let (.normal i,t) ← IteratorCells.arrayTarget h (some n) | none
    return (.normal (.object i),t)
  | .modulo n yes no => do
    let (_,condition) ← modulo x n
    return (.normal (flag (if condition then yes else no)),h)
  | .formula n a b c => do
    let (v,condition) ← modulo x n
    if condition then
      let k ← product (.ofNat a) v
      return (.normal (.primitive (.number (← sum k (.ofNat b)))),h)
    return (.normal (.primitive (.number (← quotient v (.ofNat c)))),h)

def invoke (b : Response) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  let [x,_,.object i] := fn.args | none
  guard (decide (i = source))
  response h x b

def species (p : Program) :=
  { ArrayPrepare.species with
    isArray := fun h i => if i = source then some (.normal p.input.direct,h) else none }

def ops (p : Program) : ArrayCallback.Ops State :=
  { IteratorCells.callback .undef with
    invoke := invoke p.body, allocate := ArraySpecies.create (species p) }

def request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,none⟩

variable {p : Program} {h t : Memory} {i n : Nat} {x : V} {out : Reply}

theorem initial (p : Program) : p.initial.node source = some p.input.object ∧
    p.initial.node ArrayHolder.ownId = some plain := ⟨rfl,rfl⟩

theorem allocated {r} (ok : (ops p).allocate h source n = some r) :
    ArraySpecies.Creates (species p) h source n r := ArraySpecies.create_iff.mp ok

theorem generic (p : Program) (h : Memory) (n : Nat) (ordinary : p.input.direct = false) :
    (ops p).allocate h source n = ArrayPrepare.create h n := by
  apply ArraySpecies.non_array (ops:=species p) (id:=source)
  change some (Objects.Completion.normal p.input.direct,h) = _
  rw [ordinary]

theorem predicate_new (ok : response h x (.array n) = some out) :
    ∃ i, out.1 = .normal (.object i) ∧ ArrayCallback.truth (.object i) = true ∧
      Arrays.Constructs (some arrayProto) [num n] (some (Arrays.build (some arrayProto) n [])) ∧
      h.node i = none ∧ out.2.node i = some (Arrays.build (some arrayProto) n []) := by
  obtain ⟨⟨status,_⟩,new,rest⟩ := unpack ok
  cases status with
  | normal i =>
    cases rest
    obtain ⟨made,fresh,hit,_⟩ := IteratorCells.array_created new
    exact ⟨i,rfl,rfl,made,fresh,hit⟩
  | _ => cases rest

theorem predicate_keeps {obj} (ok : response h x (.array n) = some out)
    (used : h.node i = some obj) :
    ∃ j, out.1 = .normal (.object j) ∧ j ≠ i := by
  obtain ⟨j,val,_,_,fresh,_⟩ := predicate_new ok
  exact ⟨j,val,by intro eq;subst j;rw [used] at fresh;cases fresh⟩
end JsProof.Test262.ArrayCreated
