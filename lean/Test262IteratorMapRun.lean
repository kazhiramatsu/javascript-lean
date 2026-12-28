import Test262IteratorMapObserve

/-!
A successful execution requires a normally completed array, a fully
supported projected heap and a value for both operands of every check.
The unbounded transition relation determines the target and heap
uniquely. Exhaustion of the evaluator cannot validate a claim.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)


def run (strict : Bool) (b : Body) (h : Memory) :=
  ArrayFrom.run b.context (ops strict b) 40 h .start

def verify (strict : Bool) (b : Body) (xs : List Check) (h : Memory) :
    Option Memory := do
  let z ← run strict b h
  let .normal (.object i) := z.status | none
  guard (decide (z.phase = .complete) && !z.heap.extra.unsupported)
  let view : View := ⟨strict,b,i,z.heap⟩
  guard (view.all xs)
  return z.heap

structure Completed (strict : Bool) (b : Body) (xs : List Check) (h t : Memory)
    (i : ObjectId) : Prop where
  runs : ArrayFrom.Runs b.context (ops strict b) h .start
    ⟨.complete,.normal (.object i),t⟩
  supported : t.extra.unsupported = false
  observed : View.Observed ⟨strict,b,i,t⟩ xs

def Verified (strict : Bool) (b : Body) (xs : List Check) (h t : Memory) : Prop :=
  ∃ i, run strict b h = some ⟨.complete,.normal (.object i),t⟩ ∧ Completed strict b xs h t i

variable {m : Bool} {b : Body} {h t u : Memory} {xs : List Check} {i j : ObjectId}

theorem verify_iff :
    verify m b xs h = some t ↔ Verified m b xs h t := by
  constructor
  · intro ok
    obtain ⟨⟨phase,status,heap⟩,ran,rest⟩ := unpack ok
    cases status with
    | normal v =>
      cases v with
      | object n =>
        obtain ⟨_,safe,rest⟩ := unpack rest
        obtain ⟨_,all,rest⟩ := unpack rest
        cases rest
        have ready : (decide (phase = .complete) && !heap.extra.unsupported) = true :=
          guarded safe
        rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ready
        obtain ⟨rfl,support⟩ := ready
        exact ⟨n,ran,ArrayFrom.sound ran,support,View.all_iff.mp (guarded all)⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨i,ran,done⟩
    refine repack ran ?_
    change (do
      guard (decide (ArrayFrom.Phase.complete = .complete) && !t.extra.unsupported)
      guard (View.all ⟨m,b,i,t⟩ xs)
      return t) = some t
    rw [done.supported,View.all_iff.mpr done.observed]
    rfl

theorem Completed.unique (a : Completed m b xs h t i) (b' : Completed m b xs h u j) :
    i = j ∧ t = u := by
  have eq := a.runs.unique b'.runs
  cases eq
  exact ⟨rfl,rfl⟩

theorem Completed.agrees (a : Completed m b xs h t i) :
    ∃ limit, ∀ fuel, limit ≤ fuel →
    ArrayFrom.run b.context (ops m b) fuel h .start =
      some ⟨.complete,.normal (.object i),t⟩ :=
  a.runs.complete

def Program.run (p : Program) (strict : Bool) : Option Memory := do
  let h ← verify strict p.body p.assertions (initial p.body)
  match p.second with
  | none => some h
  | some xs => verify strict p.body xs (reset h)

def Passed (p : Program) (strict : Bool) (t : Memory) : Prop :=
  ∃ h, Verified strict p.body p.assertions (initial p.body) h ∧
    match p.second with
    | none => h = t
    | some xs => Verified strict p.body xs (reset h) t

theorem run_iff {p : Program} :
    p.run m = some t ↔ Passed p m t := by
  constructor
  · intro ok
    obtain ⟨_,hit,rest⟩ := unpack ok
    refine ⟨_,verify_iff.mp hit,?_⟩
    cases second : p.second with
    | none => rw [second] at rest;exact Option.some.inj rest
    | some => rw [second] at rest;exact verify_iff.mp rest
  · rintro ⟨_,first,second⟩
    refine repack (verify_iff.mpr first) ?_
    cases other : p.second with
    | none => rw [other] at second;exact congrArg some second
    | some => rw [other] at second;exact verify_iff.mpr second
end JsProof.Test262.IteratorMap
