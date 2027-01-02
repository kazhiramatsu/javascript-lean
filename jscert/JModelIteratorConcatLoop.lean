import JModelIteratorConcatCompare

/-!
A fresh read observes the result object, done flag and value. At each iteration, read the comparison length before next and check the indexed value in the heap after next. The exhausted branch checks both fields once more.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatArrays
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatArrays (initial hooks pending ops)
open IteratorInner.ValuesPath (actions)
open IteratorTrace (Cell arrayProto)
open GeneratorMeta (key)
open Assignment.Closing (Hooks)
open ConcatClient (begin begin_eq ask effect_ask store_ask)

open IteratorConcatArrays (Loop)
open Keyed.Constructor (doneKey valueKey)

def read (a : Actions) (s : Session) (d : Values.Datum) : Code Memory (Session × V) :=
  (ask a s .next).bind fun
    | (next,.normal (.object i)) => .read fun t =>
      insist (decide (staticRead t i doneKey = some (.primitive d))) <|
        fetch (staticRead t i valueKey) fun v => .done (next,v)
    | _ => .blocked "expected an iterator result"

theorem read_eq (a : Actions) (s : Session) (d : Values.Datum) (h : Memory) :
    effect (read a s d) h = (IteratorConcatArrays.read a s h d).map ConcatPlan.pack := by
  rw [read,effect_ask,IteratorConcatArrays.read]
  apply ConcatPlan.bind_map
  rintro ⟨next,exit,t⟩
  cases exit with
  | normal v =>
    cases v with
    | object i =>
      dsimp only
      rw [effect,Flow.Linear.test]
      apply ConcatPlan.bind_map
      rintro ⟨⟩
      rw [Flow.Linear.lookup]
      apply ConcatPlan.bind_map
      intro v
      rfl
    | _ => rfl
  | _ => rfl

theorem store_read_next (a : Actions) (s : Session) (d : Values.Datum)
    (k : Session × V → Code Memory Unit) (h : Memory) :
    store ((read a s d).bind k) h = (IteratorConcatArrays.read a s h d >>= fun v =>
      store (k (v.1,v.2.1)) v.2.2) := by
  rw [store_bind,read_eq]
  cases IteratorConcatArrays.read a s h d <;> rfl

def loop (i : ObjectId) (p : Loop) : Nat → Nat → Session → Code Memory Unit
  | 0,_,_ => .blocked "comparison loop budget exhausted"
  | fuel+1,n,s => .read fun h => fetch (IteratorConcatArrays.length h i) fun k =>
    if n < k then
      (read actions s p.live).bind fun (next,v) => .read fun t =>
        insist (decide (staticRead t i (Assign.indexKey n) = some v)) <|
          loop i p fuel (n+1) next
    else
      (read actions s p.finalDone).bind fun pair =>
        insist (decide (pair.2 = .primitive p.finalValue)) (.done ())

theorem loop_eq (i : ObjectId) (p : Loop) (fuel n : Nat) (s : Session) (h : Memory) :
    store (loop i p fuel n s) h = IteratorConcatArrays.loop i p fuel n s h := by
  induction fuel generalizing n s h with
  | zero => rfl
  | succ fuel ih =>
    rw [loop,store_read,store_fetch,IteratorConcatArrays.loop]
    apply continue_eq
    intro k
    by_cases live : n < k
    · rw [ite_eq_left live,ite_eq_left live,store_read_next]
      apply continue_eq
      rintro ⟨next,v,t⟩
      dsimp only
      rw [store_read,store_test,ih]
    · rw [ite_eq_right live,ite_eq_right live,store_read_next]
      apply continue_eq
      rintro ⟨next,v,t⟩
      rw [store_test]
      rfl

def check (p : Loop) : Code Memory Unit :=
  (setup p.source).bind fun (s,i) => loop i p 33 0 s

theorem check_eq (p : Loop) : store (check p) initial = IteratorConcatArrays.check p := by
  rw [check,store_bind,setup_eq,IteratorConcatArrays.check]
  cases IteratorConcatArrays.setup p.source with
  | none => rfl
  | some z =>
    obtain ⟨s,i,h⟩ := z
    exact loop_eq i p 33 0 s h

end JsProof.JSCert.Registered.ConcatArrays
