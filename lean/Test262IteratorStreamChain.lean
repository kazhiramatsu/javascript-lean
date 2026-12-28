import Test262IteratorStreamInvoke

/-!
Expression evaluation keeps object identity and lexical writes across
direct and derived requests. A helper holding the generator's next
function does not get a private copy of the remaining yields.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

def openArray (s : State) (xs : List Datum) : Option (V × Memory) := do
  let a ← Arrays.literal (some arrayProto) (xs.map (fun v => some (.primitive v)))
  let (i,h) := s.heap.allocate a
  let (.normal v,t) ← access s.env h i iteratorKey | none
  guard (!(data t).invalid)
  return (v,t)

def base (s : State) : Base → Option (V × Memory)
  | .reference x => do return (← IteratorTrace.localValue s.heap x,s.heap)
  | .constant v => some (.primitive v,s.heap)
  | .generator => do instantiate s.heap (← s.env.generator)
  | .iife code => instantiate s.heap code
  | .arrayIterator xs => openArray s xs
  | .fresh =>
    let (i,h) := s.heap.allocate {prototype := some root}
    some (.object i,h)
  | .thisCall => some (originalThis s.env.strict,s.heap)

def chain (entry : Reply) : List Call → Option Reply
  | [] => some entry
  | a::more =>
    match entry with
    | (env,.typeError,h) => some (env,.typeError,h)
    | (env,.throwValue e,h) => some (env,.throwValue e,h)
    | (env,.normal (.object i),h) => do
      let out ← applyCall env h i a
      guard (!(data out.2.2).invalid)
      chain out more
    | _ => none

inductive Chained : Reply → List Call → Reply → Prop where
  | done : Chained entry [] entry
  | typeError : Chained (env,.typeError,h) (a::more) (env,.typeError,h)
  | thrown : Chained (env,.throwValue e,h) (a::more) (env,.throwValue e,h)
  | step (run : applyCall env h i a = some out) (valid : (data out.2.2).invalid = false)
      (next : Chained out more z) : Chained (env,.normal (.object i),h) (a::more) z

theorem Chained.run {entry xs out} (ok : Chained entry xs out) : chain entry xs = some out := by
  induction ok with
  | done | typeError | thrown => rfl
  | step first valid _ ih =>
    rw [chain]
    refine repack first ?_
    rw [valid]
    exact ih

theorem chain_iff {entry xs out} : chain entry xs = some out ↔ Chained entry xs out := by
  refine ⟨?_,Chained.run⟩
  induction xs generalizing entry with
  | nil => intro ok; cases ok;exact .done
  | cons a more ih =>
    obtain ⟨env,exit,h⟩ := entry
    cases exit with
    | typeError => intro ok; cases ok;exact .typeError
    | throwValue => intro ok; cases ok;exact .thrown
    | normal v =>
      cases v with
      | object i =>
        intro ok
        obtain ⟨z,first,rest⟩ := unpack ok
        obtain ⟨_,valid,next⟩ := unpack rest
        exact .step first (IteratorTrace.false_of_guard valid) (ih next)
      | _ => intro bad; cases bad

def evaluate (s : State) (e : Expr) : Option Reply := do
  let (v,h) ← base s e.base
  chain (s.env,.normal v,h) e.chain

def Evaluated (s : State) (e : Expr) (out : Reply) :=
  ∃ v t, base s e.base = some (v,t) ∧ Chained (s.env,.normal v,t) e.chain out

theorem eval_iff {s e out} : evaluate s e = some out ↔ Evaluated s e out := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,start,rest⟩ := unpack ok
    exact ⟨v,t,start,chain_iff.mp rest⟩
  · rintro ⟨_,_,start,ran⟩
    exact repack start ran.run

def normal (s : State) (e : Expr) : Option (V × State) := do
  let (env,.normal v,t) ← evaluate s e | none
  return (v,⟨env,t⟩)

theorem normal_iff {s e v z} :
    normal s e = some (v,z) ↔ Evaluated s e (z.env,.normal v,z.heap) := by
  constructor
  · intro ok
    obtain ⟨⟨env,exit,h⟩,ran,eq⟩ := unpack ok
    cases exit with
    | normal =>
      cases eq
      exact eval_iff.mp ran
    | _ => cases eq
  · intro ran
    exact repack (eval_iff.mpr ran) rfl
end JsProof.Test262.IteratorStream
