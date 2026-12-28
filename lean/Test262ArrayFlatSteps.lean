import Test262ArrayFlatObserve

/-!
Sequence normal expressions and completed assertions. A handled abrupt
completion continues in its own heap. The strict permit is required for
unbound mapper bodies that inspect their primitive this value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)

def Step.advance (a s : Bool) (h : Memory) : Step → Option Memory
  | .write fresh name rhs => do
    let (v,u) ← rhs.eval a s h
    writeVar u fresh name v
  | .discard c => do
    let (.normal _,u) ← c.run a s h | none
    return u
  | .throws tag c => do
    let (result,t) ← c.run a s h
    guard (agrees tag t result)
    return t
  | .method m want => do
    guard (checkMethod h m want)
    return h
  | .same x y => test false a s h x y
  | .compare x y => test true a s h x y

def Step.Done (a s : Bool) (h t : Memory) : Step → Prop
  | .write fresh name rhs =>
    ∃ v u, rhs.Evaluated a s h v u ∧ IsWrite u fresh name v t
  | .discard c => ∃ v, c.Ran a s h (.normal v,t)
  | .throws tag c => ∃ result, c.Ran a s h (result,t) ∧ Agrees tag t result
  | .method m want => h = t ∧ HasMethod h m want
  | .same x y => Tested false a s h x y t
  | .compare x y => Tested true a s h x y t

theorem step {a s h t x} (ok : Step.advance a s h x = some t) : x.Done a s h t := by
  cases x with
  | write =>
    obtain ⟨⟨_,_⟩,result,done⟩ := unpack ok
    exact ⟨_,_,evaluated result,written done⟩
  | discard =>
    obtain ⟨⟨status,_⟩,done,ok⟩ := unpack ok
    cases status <;> cases ok
    exact ⟨_,call_iff.mp done⟩
  | throws =>
    obtain ⟨⟨_,_⟩,done,ok⟩ := unpack ok
    obtain ⟨_,check,ok⟩ := unpack ok
    cases ok
    exact ⟨_,call_iff.mp done,caught (guarded check)⟩
  | method =>
    obtain ⟨_,check,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,available (guarded check)⟩
  | same | compare => exact checked ok

def execute (a s : Bool) (h : Memory) : List Step → Option Memory
  | [] => some h
  | x::xs => (x.advance a s h).bind fun t => execute a s t xs

inductive Executes (a s : Bool) : Memory → List Step → Memory → Prop where
  | nil : Executes a s h [] h
  | cons : x.Done a s h t → Executes a s t xs z → Executes a s h (x::xs) z

theorem complete {a s h t xs} (ok : execute a s h xs = some t) :
    Executes a s h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,hit,done⟩ := unpack ok
    exact .cons (step hit) (ih done)

theorem Executes.append {a s h t z xs ys} (left : Executes a s h xs t)
    (right : Executes a s t ys z) : Executes a s h (xs ++ ys) z := by
  induction left with
  | nil => exact right
  | cons one _ ih => exact .cons one (ih right)
end JsProof.Test262.ArrayFlat
