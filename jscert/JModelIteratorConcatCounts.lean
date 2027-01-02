import JModelIteratorConcatLoop

/-!
Install the counted getter on a fresh prototype and construct its receiver. Inspect lookup and invocation counters before capture, immediately afterwards, and after spreading and constructing the result array.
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

open IteratorConcatArrays (Checked counts matchesPair)
open IteratorPlan (hidden)
open IteratorStream (iteratorKey)

def counterSetup (p : Checked) : Code Memory (Actions × ObjectId × ObjectId) :=
  .read fun h =>
    let start := setLocal h "iteratorGets" true (.primitive (.number p.initial.gets))
    let start := setLocal start "iteratorCalls" true (.primitive (.number p.initial.calls))
    .write start <| (literal p.array).bind fun i => .read fun t =>
      let (getter,u) := t.allocate IteratorFrom.func
      let (cls,v) := u.allocate (IteratorPlan.ctorObject (u.nodes.length+1) (some IteratorShape.functionProto))
      let (_,w) := v.allocate {prototype := some root,properties :=
        [(key "constructor",hidden cls),(iteratorKey,.accessor (some getter) none false true)]}
      .write w <| (.action (fun z => IteratorTrace.instanceOf z cls)
        "failed to construct iterable" : Code Memory ObjectId).bind fun owner =>
          .done (counts i getter owner,owner,i)

theorem setup_counts (p : Checked) :
    effect (counterSetup p) initial =
      (IteratorConcatArrays.setupCounts p).map fun z => ((z.1,z.2.1,z.2.2.1),z.2.2.2) := by
  rw [counterSetup,effect,effect,sequence,literal,array_eq,
    IteratorConcatArrays.setupCounts]
  dsimp only
  rw [IteratorConcatArrays.literal]
  apply ConcatPlan.bind_map
  rintro ⟨i,h⟩
  rw [effect,effect,sequence,Flow.Linear.action]
  dsimp only
  apply ConcatPlan.bind_map
  rintro ⟨owner,z⟩
  rfl

def compared (i source : ObjectId) : Code Memory Unit :=
  .read fun z => fetch (IteratorStream.readArray z i) fun xs =>
    insist (decide (IteratorStream.readArray z source = some xs)) (.done ())

theorem compared_eq (i source : ObjectId) (z : Memory) :
    store (compared i source) z =
      (IteratorConcatArrays.compared z i source >>= fun _ => some z) := by
  rw [compared,store_read,store_fetch,IteratorConcatArrays.compared]
  cases IteratorStream.readArray z i with
  | none => rfl
  | some xs =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases decide (IteratorStream.readArray z source = some xs) <;> rfl

def counted (p : Checked) : Code Memory Unit :=
  (counterSetup p).bind fun (a,i,source) => .read fun h =>
    insist (matchesPair h p.before) <|
      (begin a [.object i]).bind fun s => .read fun t =>
        insist (matchesPair t p.acquired) <|
          (spread (hooks a s) s.id).bind fun xs =>
            (array xs).bind fun result => .read fun z =>
              insist (matchesPair z p.exhausted) (compared result source)

theorem counted_eq (p : Checked) : store (counted p) initial = IteratorConcatArrays.counted p := by
  rw [counted,store_bind,setup_counts,IteratorConcatArrays.counted]
  cases IteratorConcatArrays.setupCounts p with
  | none => rfl
  | some z =>
    obtain ⟨a,i,source,h⟩ := z
    have applied {A B : Type} (x : A) (k : A → Option B) : (some x >>= k) = k x := rfl
    rw [Option.map,applied,applied]
    dsimp only
    rw [store_read,store_test,store_bind,begin_eq]
    apply continue_eq
    rintro ⟨⟩
    apply continue_eq
    rintro ⟨s,t⟩
    rw [store_read,store_test,store_bind,spread_eq]
    apply continue_eq
    rintro ⟨⟩
    apply continue_eq
    rintro ⟨xs,u⟩
    rw [store_bind,array_eq]
    apply continue_eq
    rintro ⟨result,w⟩
    rw [store_read,store_test,compared_eq]
    rfl

end JsProof.JSCert.Registered.ConcatArrays
