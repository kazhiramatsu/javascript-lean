import JModelIteratorInnerOpen

/-!
An identity mapper consumes only the first level. Allocate each sentinel and its throwing method before constructing the source array. After collection, the original array is read again and must still hold those same object identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFlat
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorBox.Driver (Actions core driver byRequest property)
open IteratorStream (Source)
open IteratorPlan (Method staticRead)
open IteratorFrom (initial func)
open Iteration.Helper (Request)
open GeneratorMeta (V key)
open Keyed.Constructor (nextKey valueKey doneKey)
open Values (Datum Number)
variable {a : Actions} {i j : ObjectId} {h u : Memory} {r : Record}
open IteratorInner (Mapper KeyName extend mapActions delegated capture)
open ConcatPlan (pack)
open IteratorCollect (compare compare_eq)

open IteratorInner (yielded methodEffects)

def sentinels : List KeyName → Code Memory (List V)
  | [] => .done []
  | k::ks => (emit fun h => IteratorTrace.insert h (.action ⟨none,.raise "Test262Error"⟩)).bind
    fun methodId =>
      (emit fun t : Memory => t.allocate
        {prototype := some root,properties := [(k.key,.fresh (.object methodId))]}).bind fun id =>
          (sentinels ks).bind fun rest => .done (.object id::rest)

theorem sentinels_eq (ms : List KeyName) (h : Memory) :
    effect (sentinels ms) h = some (IteratorInner.poisoned h ms) := by
  induction ms generalizing h with
  | nil => rfl
  | cons k ks ih =>
    rw [sentinels,sequence,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

def preserve (arr : ObjectId) (xs : List V) (a : Actions) (i : ObjectId) : Code Memory Unit :=
  (compare a i (.object i) xs).bind fun _ => .read fun z =>
    insist (decide (IteratorStream.readArray z arr = some xs)) (.done ())

theorem preserved {arr : ObjectId} {xs : List V} (run : Ends (preserve arr xs a i) h () u) :
    Ends (compare a i (.object i) xs) h () u ∧ IteratorStream.readArray u arr = some xs := by
  obtain ⟨_,t,collected,next⟩ := AsyncMachine.bind.mp run
  have last := relation.mp next
  rw [Flow.Runs.read_iff] at last
  obtain ⟨ok,done⟩ := AsyncMachine.checked.mp (relation.mpr last)
  cases relation.mp done
  exact ⟨collected,of_decide_eq_true ok⟩

def level (members : List KeyName) : Code Memory Unit :=
  (sentinels members).bind fun xs =>
    fetch (Arrays.literal (some IteratorTrace.arrayProto) (xs.map some)) fun obj =>
      (emit (fun t : Memory => t.allocate obj)).bind fun arr =>
        (emit fun h => IteratorStream.create h IteratorStream.finiteProto [.flag true]).bind fun
          | .object gen =>
            let methods := extend (yielded gen arr) (extend IteratorInner.ValuesPath.actions methodEffects)
            (start methods IteratorInner.identity gen).bind fun (a,i) => preserve arr xs a i
          | _ => .blocked "expected a generator object"

theorem level_eq (members : List KeyName) :
    store (level members) initial = IteratorInner.level members := by
  rw [level,store_bind,sentinels_eq,IteratorInner.level]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [store_fetch]
  apply continue_eq
  intro obj
  rw [store_bind,emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [store_bind,emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some,IteratorStream.create]
  refine (handoff _ _ (start_eq _ _ _ _) (preserve _ _)).trans ?_
  apply continue_eq
  rintro ⟨a,i,t⟩
  dsimp only
  rw [preserve,store_then,compare_eq]
  apply continue_eq
  intro z
  rw [store_read,store_test]
  rfl

end JsProof.JSCert.Registered.IteratorFlat
