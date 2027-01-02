import JModelIteratorConcatSource
import JModelArrayBareMethods

/-!
The comparison array uses an independent spread followed by Array.prototype.concat on a fresh receiver. It runs after Iterator.concat acquisition, with the same argument array and the post-acquisition heap.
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

open IteratorConcatArrays (concatOps arrayConcat Input)

def concatenate (target : ObjectId) : Code Memory ObjectId :=
  (emit (fun h : Memory => h.allocate IteratorStream.fresh)).bind fun i =>
    .read fun t => insist (decide (staticRead t i (key "concat") = some (.object arrayConcat))) <|
    (spread (core actions) target).bind fun args =>
      (Flow.ConcatSchedule.invoke (BareArray.concat concatOps) .reserve (.object i) args 32).bind fun
        | .normal (.object value) => .read fun z => insist (!(data z).invalid) (.done value)
        | _ => .blocked "comparison concat failed"

theorem concatenate_eq (target : ObjectId) (h : Memory) :
    effect (concatenate target) h = IteratorConcatArrays.concatenate h target := by
  have applied {A B : Type} (x : A) (k : A → Option B) : (some x >>= k) = k x := rfl
  rw [concatenate,sequence,emit_effect,applied,effect,Flow.Linear.test,
    IteratorConcatArrays.concatenate]
  dsimp only
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,spread_eq]
  apply continue_eq
  rintro ⟨args,u⟩
  rw [sequence,Flow.Linear.effect_of_implements
    (Flow.ConcatSchedule.invoke_iff (BareArray.concat_ok concatOps) _ _ _)]
  apply continue_eq
  rintro ⟨exit,z⟩
  cases exit with
  | normal v =>
    cases v with
    | object i => dsimp only; rw [effect,Flow.Linear.test]; rfl
    | _ => rfl
  | _ => rfl

def setup : Input → Code Memory (Session × ObjectId)
  | .one xs => (literal xs).bind fun i =>
    (begin actions [.object i]).bind fun s => .done (s,i)
  | .many xs => (source xs).bind fun target => .read fun h =>
    insist (installed h) <|
      (spread (core actions) target).bind fun vs =>
        (begin actions vs).bind fun s =>
          (concatenate target).bind fun i => .done (s,i)

theorem setup_eq (input : Input) :
    effect (setup input) initial = (IteratorConcatArrays.setup input).map ConcatPlan.pack := by
  cases input with
  | one xs =>
    rw [setup,sequence,literal,array_eq,IteratorConcatArrays.setup,IteratorConcatArrays.literal]
    apply ConcatPlan.bind_map
    rintro ⟨i,h⟩
    rw [sequence,begin_eq]
    apply ConcatPlan.bind_map
    rintro ⟨s,t⟩
    rfl
  | many xs =>
    rw [setup,sequence,source_eq,IteratorConcatArrays.setup]
    apply ConcatPlan.bind_map
    rintro ⟨target,h⟩
    rw [effect,Flow.Linear.test]
    apply ConcatPlan.bind_map
    rintro ⟨⟩
    rw [sequence,spread_eq]
    apply ConcatPlan.bind_map
    rintro ⟨vs,u⟩
    rw [sequence,begin_eq]
    apply ConcatPlan.bind_map
    rintro ⟨s,t⟩
    rw [sequence,concatenate_eq]
    apply ConcatPlan.bind_map
    rintro ⟨i,z⟩
    rfl

theorem setup_iff {input : Input} {s : Session} {i : ObjectId} {h : Memory} :
    Ends (setup input) initial (s,i) h ↔ IteratorConcatArrays.setup input = some (s,i,h) := by
  rw [relation,Flow.Linear.runs_iff,setup_eq,ConcatPlan.packed]

end JsProof.JSCert.Registered.ConcatArrays
