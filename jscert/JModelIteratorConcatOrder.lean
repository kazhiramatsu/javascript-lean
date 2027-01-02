import JModelIteratorConcatLoop

/-!
The two distinct iterable callbacks share an append log. The program checks that log just after method capture, then checks the full log and both result fields at each observation.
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

open IteratorConcatArrays (After Order readLog iterable)

def observation (a : Actions) (log : ObjectId) (s : Session) (seen : After) :
    Code Memory Session :=
  (read a s seen.done).bind fun (next,v) => .read fun t =>
    insist (decide (v = .primitive seen.value)) <|
      insist (readLog t log seen.log) (.done next)

theorem observation_eq (a : Actions) (log : ObjectId) (s : Session) (seen : After) (h : Memory) :
    effect (observation a log s seen) h = IteratorConcatArrays.observation a log s h seen := by
  rw [observation,sequence,read_eq,IteratorConcatArrays.observation]
  cases IteratorConcatArrays.read a s h seen.done with
  | none => rfl
  | some z =>
    obtain ⟨next,v,t⟩ := z
    have applied {A B : Type} (x : A) (k : A → Option B) : (some x >>= k) = k x := rfl
    rw [Option.map,applied,applied]
    dsimp only [ConcatPlan.pack]
    rw [effect,Flow.Linear.test,Flow.Linear.test]
    rfl

theorem recorded {a : Actions} {log : ObjectId} {s next : Session} {seen : After} {h t : Memory}
    (ran : Ends (observation a log s seen) h next t) :
    Ends (read a s seen.done) h (next,.primitive seen.value) t ∧
      IteratorStream.readArray t log = some (seen.log.map Objects.Value.primitive) := by
  have ok := Flow.Linear.trace_iff.mp ran
  rw [observation_eq] at ok
  obtain ⟨got,journal⟩ := IteratorConcatArrays.recorded ok
  exact ⟨Flow.Linear.trace_iff.mpr ((read_eq _ _ _ _).trans (ConcatPlan.packed.mpr got)),journal⟩

def ordered (p : Order) : Code Memory Unit :=
  (emit fun h : Memory => h.allocate IteratorStream.fresh).bind fun log => .read fun h =>
    let (a,i,t) := iterable h log p.first
    let (b,j,u) := iterable t log p.last
    let c := IteratorInner.extend a (IteratorInner.extend b actions)
    .write u <| (begin c [i,j]).bind fun s => .read fun v =>
      insist (readLog v log p.initial) <|
        (observation c log s p.before).bind fun q =>
          (observation c log q p.after).bind fun _ => .done ()

theorem ordered_eq (p : Order) : store (ordered p) initial = IteratorConcatArrays.ordered p := by
  have applied {A B : Type} (x : A) (k : A → Option B) : (some x >>= k) = k x := rfl
  rw [ordered,store_bind,emit_effect,applied,store_read,store_write,
    store_bind,begin_eq,IteratorConcatArrays.ordered]
  dsimp only
  apply continue_eq
  rintro ⟨s,v⟩
  rw [store_read,store_test,store_bind,observation_eq]
  apply continue_eq
  rintro ⟨⟩
  apply continue_eq
  rintro ⟨q,w⟩
  rw [store_bind,observation_eq]
  rfl

end JsProof.JSCert.Registered.ConcatArrays
