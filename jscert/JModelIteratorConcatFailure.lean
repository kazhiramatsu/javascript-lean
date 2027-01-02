import JModelIteratorConcatBatch
import Test262IteratorConcatSteps

/-!
Recording the first failure binds the helper before its first request. An error must match the expected kind and constructor, after which the caller can inspect counters or resume the same helper.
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
abbrev Setup := IteratorConcatSteps.Context

def thrown (c : Setup) (x : Trial) : Code Memory Session :=
  .read fun h => fetch (reserve h .constant x.name) fun _ =>
    (begin (actions c) (arguments c)).bind fun s => .read fun t =>
      let u := IteratorConcatSteps.bind c s t x.name
      .write u <| insist (current c s u x.name) <|
        (ask (actions c) s .next).bind fun pair =>
          .read fun z => insist (IteratorTrace.found z (some x.error) pair.2) (.done pair.1)

theorem thrown_eq (c : Setup) (x : Trial) (h : Memory) :
    effect (thrown c x) h = IteratorConcatSteps.thrown c h x := by
  rw [thrown,effect,Flow.Linear.lookup,IteratorConcatSteps.thrown]
  apply continue_eq
  intro _
  rw [sequence,begin_eq]
  apply continue_eq
  rintro ⟨s,t⟩
  dsimp only
  rw [effect,effect,Flow.Linear.test]
  apply continue_eq
  rintro ⟨⟩
  rw [effect_ask]
  apply continue_eq
  rintro ⟨u,exit,z⟩
  rw [effect,Flow.Linear.test]
  rfl

theorem thrown_iff {c : Setup} {x : Trial} {h t : Memory} {s : Session} :
    Ends (thrown c x) h s t ↔ IteratorConcatSteps.thrown c h x = some (s,t) := by
  rw [relation,Flow.Linear.runs_iff,thrown_eq]

def counted (x : Trial) : Code Memory Unit :=
  fetch x.count fun v =>
    (emit fun h => setup h x.body none).bind fun c =>
      (thrown c x).bind fun _ => .read fun z =>
        insist (decide (localValue z "returnCalls" = some (.primitive v))) (.done ())

theorem counted_eq (x : Trial) (h : Memory) :
    store (counted x) h = IteratorConcatSteps.counted h x := by
  rw [counted,store_fetch,IteratorConcatSteps.counted]
  apply continue_eq
  intro v
  have applied {A B : Type} (a : A) (k : A → Option B) : (some a >>= k) = k a := rfl
  rw [store_bind,emit_effect,applied,store_bind,thrown_eq]
  dsimp only
  apply continue_eq
  rintro ⟨s,t⟩
  rw [store_read,store_test]
  rfl

end JsProof.JSCert.Registered.ConcatSteps
