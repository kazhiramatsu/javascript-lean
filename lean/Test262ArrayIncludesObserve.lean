import Test262ArrayIncludesAccess
import Test262ArrayIncludesProxy

/-!
All calls are evaluated on the heap left by their predecessor.
The fresh getter objects and fresh log arrays each replace an
outer var binding. The old array is never reused for a new log.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIncludes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool eq3)
open ArrayPrepare.Read (small raises endRaises)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)

def mark (h : Memory) (i : ObjectId) (keys : List Text) :=
  checkedField h global (key "calls") (.object i) &&
    IteratorCells.atLength h i keys.length (keys.map fun s => some (.text s))

def observe (h : Memory) (expect : Nat × Datum) : Bool :=
  match Indexed.read h global (key "obj") with
  | some (.object i) => checkedField h i (indexKey expect.1) (.primitive expect.2)
  | _ => false

def logged (a : Trap) (h : Memory) (x : Logged) : Option Memory := do
  let (i,t) ← reset h
  let u ← call a.lookup t proxyId x.check
  guard (mark u i x.keys)
  return u

def clean (e : Effect) (h : Memory) (c : Check) : Option Memory := do
  let (i,t) ← create h
  guard (checkedField t global (key "obj") (.object i))
  call (access e i) t i c

def LoggedCall (a : Trap) (h : Memory) (x : Logged) (t : Memory) :=
  ∃ i u, reset h = some (i,u) ∧ Called a.lookup u proxyId x.check t ∧
    mark t i x.keys = true

def FreshCall (e : Effect) (h : Memory) (c : Check) (t : Memory) :=
  ∃ i u, create h = some (i,u) ∧ checkedField u global (key "obj") (.object i) = true ∧
    Called (access e i) u i c t

def original := base (variableSlot plain (key "includes") (.object methodId))

def originalAccess :=
  ArrayEdge.resolved original "includes" methodId &&
    checkedField original global (key "includes") (.object methodId)

def direct (p : Datum × Datum) : Request :=
  ⟨.includes,.primitive p.1,.primitive p.2,none⟩

def failEarly (p : Datum × Datum) :=
  decide (p.1 = .undef ∨ p.1 = .null)

def Early (p : Datum × Datum) :=
  (p.1 = .undef ∨ p.1 = .null) ∧
  Searches (ops (fun _ _ _ => none)) original (direct p) ⟨.typeError,original,[]⟩

variable {h t : Memory} {i : ObjectId} {keys : List Text} {e : Effect} {a : Trap}
  {x : Logged} {c : Check} {p : Datum × Datum}

theorem writes_visible {p : Nat × Datum} (ok : observe h p = true) :
    ∃ i, Get IteratorCells.invoke h global (key "obj") (.object global)
      h.nodes.length (.normal (.object i),h) ∧
      Get IteratorCells.invoke h i (indexKey p.1) (.object i) h.nodes.length
        (.normal (.primitive p.2),h) := by
  rw [observe] at ok
  split at ok
  next hit => exact ⟨_,Indexed.get_data hit _,checked_get ok⟩
  next => cases ok

theorem compared (ok : mark h i keys = true) :
    let (j,t) := h.allocate (literal (keys.map fun s => some (.text s)))
    Get IteratorCells.invoke h global (key "calls") (.object global)
      h.nodes.length (.normal (.object i),h) ∧
    Get IteratorCells.invoke h i lengthKey (.object i) h.nodes.length (.normal (num keys.length),h) ∧
    ∃ n, Indexed.size t i = some n ∧ n ≤ 16 ∧ ∀ k, k < n → ∃ v,
      Get IteratorCells.invoke t i (indexKey k) (.object i) t.nodes.length (.normal v,t) ∧
      Get IteratorCells.invoke t j (indexKey k) (.object j) t.nodes.length (.normal v,t) := by
  rw [mark,IteratorCells.atLength] at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨binding,len,_,each⟩ := ok
  obtain ⟨_,size,bound,allRead⟩ := IteratorCells.comparisons each
  exact ⟨checked_get binding,Indexed.get_data (of_decide_eq_true len) _,_,size,bound,
    fun _ lt => IteratorCells.matched (allRead _ lt) _⟩

theorem logged_iff : logged a h x = some t ↔ LoggedCall a h x t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,init,rest⟩ := unpack ok
    obtain ⟨_,run,rest⟩ := unpack rest
    obtain ⟨_,yes,last⟩ := unpack rest
    cases last
    exact ⟨_,_,init,call_iff.mp run,guarded yes⟩
  · rintro ⟨_,_,init,steps,yes⟩
    exact repack init (repack (call_iff.mpr steps) (repack (GeneratorMeta.entrust yes) rfl))

theorem clean_iff : clean e h c = some t ↔ FreshCall e h c t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,init,rest⟩ := unpack ok
    obtain ⟨_,yes,run⟩ := unpack rest
    exact ⟨_,_,init,guarded yes,call_iff.mp run⟩
  · rintro ⟨_,_,init,yes,steps⟩
    exact repack init (repack (GeneratorMeta.entrust yes) (call_iff.mpr steps))

theorem nullish (bad : p.1 = .undef ∨ p.1 = .null) : Early p := by
  refine ⟨bad,((ArraySearch.run_iff (fuel:=0)).mp (ArraySearch.nullish ?_)).1⟩
  cases bad with
  | inl u => exact .inr (congrArg Value.primitive u)
  | inr n => exact .inl (congrArg Value.primitive n)

theorem early_iff : failEarly p = true ↔ Early p := by
  rw [failEarly,decide_eq_true_iff]
  exact ⟨nullish,And.left⟩

end JsProof.Test262.ArrayIncludes
