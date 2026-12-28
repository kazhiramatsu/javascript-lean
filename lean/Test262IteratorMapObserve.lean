import Test262IteratorMapMapper

/-!
Script this is the global this value in both modes. The bare call
returning this follows ordinary call binding. No properties of the
global object are in scope. Require successful ordinary Get at every
step and compare two present values with SameValue.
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


structure View where
  strict : Bool
  body : Body
  target : ObjectId
  heap : Memory

def View.binding (s : View) (x : String) : Option V :=
  if x = "this" then some (.object Id.global) else
  match s.body,x with
  | .list ..,"calls" | .args,"args"
  | .values,"thisVals" | .receiver _,"thisVals" => some (.object Id.log)
  | .list _ _ true,"thisArg" | .receiver .explicit,"thisVal" => some (.object Id.explicit)
  | .receiver .global,"global" => (bind s.strict s.heap .undef).map Prod.fst
  | .list ..,"result" | .values,"result" | .lengths,"result" | .pair,"result" =>
      some (.object s.target)
  | .pair,"firstIterResult" | .args,"firstResult" => some (.object Id.firstResult)
  | .pair,"secondIterResult" | .args,"secondResult" => some (.object Id.secondResult)
  | .pair,"thirdIterResult" => some (.object Id.thirdResult)
  | .values,"firstReturnVal" => some (.object Id.firstReturn)
  | .values,"secondReturnVal" => some (.object Id.secondReturn)
  | _,_ => none

def project (h : Memory) : V → List Key → Option V
  | v,[] => some v
  | .object i,k::ks => do
    guard (i != Id.global)
    project h (← Indexed.read h i k) ks
  | _,_ => none

def View.resolve (s : View) : Root → Option V
  | .literal d => some (.primitive d)
  | .variable x => s.binding x

def View.read (s : View) (p : Path) : Option V := do
  project s.heap (← s.resolve p.root) p.fields

def View.holds (s : View) (a : Check) : Bool :=
  match s.read a.left with
  | none => false
  | some v => decide (s.read a.right = some v)

def View.all (s : View) (xs : List Check) := xs.all s.holds

def View.Observed (s : View) (xs : List Check) : Prop :=
  ∀ a ∈ xs, ∃ v, s.read a.left = some v ∧ s.read a.right = some v

inductive Reads (h : Memory) : V → List Key → V → Prop where
  | done : Reads h x [] x
  | field (nonglobal : i ≠ Id.global)
      (data : ∀ call, Get call h i k (.object i) h.nodes.length (.normal v,h))
      (tail : Reads h v ks w) : Reads h (.object i) (k::ks) w

theorem projection {h x ks w} (ok : project h x ks = some w) : Reads h x ks w := by
  induction ks generalizing x with
  | nil => rw [project] at ok;cases ok;exact .done
  | cons k ks ih =>
    cases x with
    | object i =>
      obtain ⟨_,safe,rest⟩ := unpack ok
      obtain ⟨_,hit,ran⟩ := unpack rest
      have diff : i ≠ Id.global := by
        intro eq;rw [eq] at safe;cases safe
      exact .field diff (Indexed.get_data hit) (ih ran)
    | _ => cases ok

theorem View.resolved {s : View} {p v} (ok : s.read p = some v) :
    ∃ x, s.resolve p.root = some x ∧ Reads s.heap x p.fields v := by
  obtain ⟨_,hit,ran⟩ := unpack ok
  exact ⟨_,hit,projection ran⟩

theorem View.all_iff {s : View} {xs} :
    s.all xs = true ↔ s.Observed xs := by
  rw [all,Values.checked_all,Observed]
  constructor
  · intro ok a mem
    have test := ok a mem
    rw [holds] at test
    cases read : s.read a.left with
    | none => rw [read] at test;cases test
    | some v => rw [read] at test;exact ⟨_,rfl,of_decide_eq_true test⟩
  · intro obs a mem
    obtain ⟨v,left,right⟩ := obs a mem
    rw [holds,left]
    exact decide_eq_true right
end JsProof.Test262.IteratorMap
