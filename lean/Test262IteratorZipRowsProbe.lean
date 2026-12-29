import Test262IteratorZipRowsDrive
import Test262ClassProbe

/-!
Projection to the existing propertyHelper write, readback, restore and
delete proof for enumerable string data properties. The resulting heap
is installed back into the zip state before checking exhaustion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Classes.WithProperties (trip trip_probe trial trial_different Probe)

def asStore (h : Memory) : Classes.Store := ⟨h.nodes,{}⟩

def probe (h : Memory) (i : ObjectId) (s : Text) (v : V) : Option Memory := do
  let obj ← h.node i
  guard (decide (obj.own (.string s) = some (.fresh v)))
  let test ← trial v
  let t := trip (asStore h) i obj (.string s) v test true
  return {h with nodes := t.nodes}

theorem probed {h i s v t} (ok : probe h i s v = some t) :
    ∃ test, trial v = some test ∧ v ≠ test ∧ t.extra = h.extra ∧
      ∀ call, Probe call (asStore h) i (.string s) v test true (asStore t) := by
  obtain ⟨obj,node,ok⟩ := unpack ok
  obtain ⟨_,own,ok⟩ := unpack ok
  obtain ⟨test,chosen,ok⟩ := unpack ok
  cases ok
  have old : (asStore h).node i = some obj := node
  exact ⟨test,chosen,trial_different chosen,rfl,
    fun call => trip_probe call old (of_decide_eq_true (guarded own)) test⟩

def probeAll (i : ObjectId) : List (Key × V) → Memory → Option Memory
  | [],h => some h
  | (.symbol _,_)::_,_ => none
  | (.string s,v)::tail,h => do probeAll i tail (← probe h i s v)

inductive ProbedAll (i : ObjectId) : List (Key × V) → Memory → Memory → Prop where
  | done : ProbedAll i [] h h
  | step (chosen : trial v = some test) (different : v ≠ test) (kept : u.extra = h.extra)
      (observed : ∀ call, Probe call (asStore h) i (.string s) v test true (asStore u))
      (tail : ProbedAll i rest u t) : ProbedAll i ((.string s,v)::rest) h t

theorem probe_all {i xs h t} (ok : probeAll i xs h = some t) : ProbedAll i xs h t := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons pair rest ih =>
    obtain ⟨k,v⟩ := pair
    cases k with
    | symbol => cases ok
    | string s =>
      obtain ⟨u,a,b⟩ := unpack ok
      obtain ⟨test,chosen,ne,saved,p⟩ := probed a
      exact .step chosen ne saved p (ih b)

end JsProof.Test262.IteratorZipRows
