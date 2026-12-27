import Test262KeyedCombineNative

/-!
GetSetRecord on unmodified Map and Set arguments is heap preserving.
Prove this from Number coercion and each read. Acceptance also confirms
the exact identity of both callable methods.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

variable {s : State} {i j : ObjectId} {h t : World} {n : Native}

theorem size_frame {ops : Keyed.RecordOps ObjectBox.State} {num : Number} {m : Keyed.Size}
    (ok : Keyed.sizeValue ops h num = (.normal m,t)) : t = h := by
  rw [Keyed.sizeValue] at ok
  by_cases eq : num = .nan
  · rw [ite_eq_left eq] at ok;cases ok
  · rw [ite_eq_right eq] at ok
    cases shape : ArraySearch.truncate num <;> rw [shape] at ok <;> cases ok <;> rfl

theorem constant_size {m : Keyed.Size}
    (ok : Keyed.ReadSize (recordOps s) h j m t) : t = h := by
  obtain ⟨v,w,k,z,read,number,size⟩ := ok
  change readNative s h j Keyed.sizeKey = _ at read
  rw [readNative,ite_eq_left rfl] at read
  obtain ⟨_,input,done⟩ := unpack read
  cases done
  obtain ⟨tab,_,_,_,rfl⟩ := size_ok input
  change some (Completion.normal (Number.ofNat (Keyed.size tab.entries)),h) = some (.normal k,z) at number
  cases number
  exact size_frame size

theorem pure_read {k : Key} {id : ObjectId}
    (ok : Keyed.ReadMethod (recordOps s) h i k id t) : t = h := by
  have read : readNative s h i k = some (.normal (.object id),t) := ok.1
  unfold readNative at read
  split at read
  · obtain ⟨_,_,done⟩ := unpack read
    cases done;rfl
  · exact (KeyedRecord.data_iff.mp read).2

theorem record_same {r : Keyed.Record}
    (ok : Keyed.ReadRecord (recordOps s) h j r t) : t = h := by
  obtain ⟨_,_,_,size,has,keys⟩ := ok
  exact (pure_read keys).trans ((pure_read has).trans (constant_size size))

theorem native_sound (ok : native s i j = some n) : Prepared s i j n := by
  unfold native at ok
  cases left : s.table i with
  | none => rw [left] at ok;cases ok
  | some tab =>
    obtain ⟨b,xs⟩ := tab
    rw [left] at ok
    cases b <;> try contradiction
    have slot : KeyedTable.slots s i = some .set := by
      unfold KeyedTable.slots;rw [left];rfl
    dsimp only at ok
    rw [Keyed.receiver_ok slot] at ok
    obtain ⟨_,right,ok⟩ := unpack ok
    obtain ⟨⟨out,_⟩,record,ok⟩ := unpack ok
    cases out <;> try contradiction
    obtain ⟨_,check,done⟩ := unpack ok
    cases done
    have proof := Keyed.record_iff.mp record
    rw [record_same proof] at proof
    exact ⟨left,right,proof,of_decide_eq_true (guarded check)⟩

theorem native_complete (ok : Prepared s i j n) : native s i j = some n := by
  obtain ⟨left,right,record,check⟩ := ok
  have slot : KeyedTable.slots s i = some .set := by
    unfold KeyedTable.slots;rw [left];rfl
  unfold native
  rw [left]
  dsimp only
  rw [Keyed.receiver_ok slot]
  refine repack right (repack (Keyed.record_iff.mpr record) ?_)
  exact repack (x := ()) (by rw [decide_eq_true check];rfl) rfl

theorem native_iff : native s i j = some n ↔ Prepared s i j n :=
  ⟨native_sound,native_complete⟩
end JsProof.Test262.KeyedCombine
