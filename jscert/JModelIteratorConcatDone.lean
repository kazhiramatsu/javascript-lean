import JModelIteratorConcatSpread
import JModelIteratorCollectStore

/-!
The done check precedes the value getter. Even substituting a getter with different writes and failures cannot change a step that read true. The script also reads the counter after collecting all repeated inputs.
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

theorem skip_value {S E M I R A : Type} (spec : Spread.Ops S E M I R A)
    (r : Spread.Record I M) {h t u : S} {packet : R}
    (advanced : spec.advance h r.iterator r.method = (.ok packet,t))
    (endOfInput : spec.done t packet = (.ok true,u))
    (other : S → R → Spread.Reply S E A) :
    Ends (Flow.Iteration.nextValue {spec with value := other} r) h (.error .exhausted) u := by
  rw [relation,Flow.Linear.runs_iff,Flow.Iteration.next_effect,Spread.stepValue]
  dsimp only
  rw [advanced]
  dsimp only
  rw [endOfInput]
  rfl

def arrayFrom (a : Actions) (s : Session) : Code Memory Unit :=
  IteratorCollect.observe a (hooks a s) s.id (.object s.id) 24 fun _ => .done ()

theorem arrayFrom_eq (a : Actions) (s : Session) (h : Memory) :
    store (arrayFrom a s) h = IteratorConcatArrays.arrayFrom a s h := by
  rw [arrayFrom,IteratorCollect.observe_eq,IteratorConcatArrays.arrayFrom]
  rfl

def done (n : Values.Number) (copies : Nat) (v : Values.Datum) : Code Memory Unit :=
  let (a,i,h) := IteratorConcatArrays.empty n
  .write h <| (begin a (List.replicate copies i)).bind fun s =>
    (arrayFrom a s).bind fun _ => .read fun z =>
      insist (decide (localValue z "valueAccesses" = some (.primitive v))) (.done ())

theorem done_eq (n : Values.Number) (copies : Nat) (v : Values.Datum) :
    store (done n copies v) initial = IteratorConcatArrays.done n copies v := by
  rw [done,store_write,store_bind,begin_eq,IteratorConcatArrays.done]
  dsimp only
  apply continue_eq
  rintro ⟨s,t⟩
  rw [store_then,arrayFrom_eq]
  apply continue_eq
  intro z
  rw [store_read,store_test]
  rfl

theorem observed {n : Values.Number} {copies : Nat} {v : Values.Datum} {z : Memory}
    (ran : Ends (done n copies v) initial () z) :
    ∃ a i h s t, IteratorConcatArrays.empty n = (a,i,h) ∧
      Ends (begin a (List.replicate copies i)) h s t ∧ Ends (arrayFrom a s) t () z ∧
      localValue z "valueAccesses" = some (.primitive v) := by
  have ok := store_iff.mp (relation.mp ran)
  rw [done_eq] at ok
  obtain ⟨a,i,h,s,t,setup,start,collect,counter⟩ := IteratorConcatArrays.observed_accesses ok
  exact ⟨_,_,_,_,_,setup,ConcatClient.begin_iff.mpr start,relation.mpr
    (store_iff.mpr ((arrayFrom_eq _ _ _).trans collect)),counter⟩

end JsProof.JSCert.Registered.ConcatArrays
