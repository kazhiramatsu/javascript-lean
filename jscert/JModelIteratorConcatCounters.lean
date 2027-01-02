import JModelIteratorConcatFailure

/-!
After the initial exception, obtain a done result, read next and open counters, then compare return counts before and after a second done result. The two done objects have distinct addresses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatSteps
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session initial installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatSteps (Trial Counts Observations Extra Closing actions arguments setup
  matchesExpected current withCount shared)
open IteratorFrom (ObjectResult)
open GeneratorMeta (key)
open ConcatClient (begin begin_eq ask store_ask effect_ask each each_eq)

def pair (c : Setup) (e : Extra) (q : Observations) (s : Session) : Code Memory Unit :=
  (ask (actions c) s .next).bind fun (a,exit) => .read fun t =>
    insist (matchesExpected (exit,t) q.afterNext) <|
    insist (decide (staticRead t e.calls (key "nextCalls") = some (.primitive q.next))) <|
    insist (decide (staticRead t e.calls (key "openCalls") = some (.primitive q.openCalls))) <|
    fetch (staticRead t e.calls (key "returnCalls")) fun before =>
      (ask (actions c) a .leave).bind fun second => .read fun u =>
        insist (matchesExpected (second.2,u) q.afterReturn) <|
        insist (decide (staticRead u e.calls (key "returnCalls") = some before)) (.done ())

theorem pair_eq (c : Setup) (e : Extra) (q : Observations) (s : Session) (h : Memory) :
    store (pair c e q s) h = IteratorConcatSteps.completedPair c e q s h := by
  rw [pair,store_ask,IteratorConcatSteps.completedPair]
  apply continue_eq
  rintro ⟨a,exit,t⟩
  dsimp only
  rw [store_read,store_test,store_test,store_test,store_fetch]
  apply continue_eq
  rintro ⟨⟩
  apply continue_eq
  rintro ⟨⟩
  apply continue_eq
  rintro ⟨⟩
  apply continue_eq
  intro before
  rw [store_ask]
  apply continue_eq
  rintro ⟨b,y,u⟩
  rw [store_read,store_test,store_test]
  rfl

def tracked (n : Counts) (r : ObjectResult) (q : Observations) (x : Trial) : Code Memory Unit :=
  (emit fun h => setup h x.body (some (n,r))).bind fun c =>
    fetch c.track fun e =>
      (thrown c x).bind fun s => .read fun u =>
        insist (current c s u x.name) (pair c e q s)

theorem tracked_eq (n : Counts) (r : ObjectResult) (q : Observations) (x : Trial) (h : Memory) :
    store (tracked n r q x) h = IteratorConcatSteps.tracked n r q h x := by
  have applied {A B : Type} (a : A) (k : A → Option B) : (some a >>= k) = k a := rfl
  rw [tracked,store_bind,emit_effect,applied,store_fetch,IteratorConcatSteps.tracked]
  dsimp only
  apply continue_eq
  intro e
  rw [store_bind,thrown_eq]
  apply continue_eq
  rintro ⟨s,u⟩
  rw [store_read,store_test,pair_eq]

theorem no_restart {n : Counts} {r : ObjectResult} {q : Observations} {x : Trial}
    {h z : Memory} (ran : Ends (tracked n r q x) h () z) :
    ∃ c e a u t i j, let config := setup h x.body (some (n,r))
      c = config.1 ∧ c.track = some e ∧ Ends (thrown c x) config.2 a u ∧
      IteratorConcatSteps.SameCounters e q t z ∧ data z = data u ∧ i ≠ j ∧
      IteratorResult.Created u root .undef true i t ∧ IteratorResult.Created t root .undef true j z := by
  have ok := store_iff.mp (relation.mp ran)
  rw [tracked_eq] at ok
  obtain ⟨c,e,a,u,t,i,j,eq,got,hit,rest⟩ := IteratorConcatSteps.no_restart ok
  exact ⟨c,e,a,u,t,i,j,eq,got,thrown_iff.mpr hit,rest⟩

end JsProof.JSCert.Registered.ConcatSteps
