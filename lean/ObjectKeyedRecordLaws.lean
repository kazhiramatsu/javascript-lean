import ObjectKeyedRecord

/-!
A successful record fixes the values and order of all three methods
and the size conversion. Early failures retain the exact post-operation
heap and are independent of the later operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

variable {S : Type} {ops : RecordOps S} {h t u z : Heap S}
  {i j : ObjectId} {k : Key} {raw : Value} {n : Number} {count : Size}

def ReadMethod (ops : RecordOps S) (h : Heap S) (i : ObjectId) (k : Key)
    (j : ObjectId) (t : Heap S) :=
  ops.read h i k = some (.normal (.object j),t) ∧ ops.callable t j = true

def ReadSize (ops : RecordOps S) (h : Heap S) (i : ObjectId) (count : Size) (u : Heap S) :=
  ∃ raw t n z, ops.read h i sizeKey = some (.normal raw,t) ∧
    ops.number t raw = some (.normal n,z) ∧ sizeValue ops z n = (.normal count,u)

def ReadRecord (ops : RecordOps S) (h : Heap S) (i : ObjectId) (r : Record) (z : Heap S) :=
  r.collection = i ∧ ∃ t u, ReadSize ops h i r.size t ∧
    ReadMethod ops t i hasKey r.has u ∧ ReadMethod ops u i keysKey r.keys z

theorem method_iff : readMethod ops h i k = some (.normal j,t) ↔
    ReadMethod ops h i k j t := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,got,ok⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | normal v =>
      cases v with
      | object x =>
        dsimp only [Outcome.bind] at ok
        split at ok
        next can => cases ok;exact ⟨got,can⟩
        cases ok
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨found,can⟩
    rw [readMethod,found]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [ite_eq_left can]

theorem size_iff : readSize ops h i = some (.normal count,u) ↔ ReadSize ops h i count u := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,got,ok⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | normal v =>
      obtain ⟨⟨num,_⟩,converted,ok⟩ := Assign.bind_some_iff.mp ok
      cases num with
      | normal n => exact ⟨_,_,_,_,got,converted,Option.some.inj ok⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,_,_,_,got,converted,size⟩
    exact Assign.bind_some_iff.mpr ⟨_,got,Assign.bind_some_iff.mpr
      ⟨_,converted,congrArg some size⟩⟩

theorem record_iff {r : Record} :
    record ops h (.object i) = some (.normal r,z) ↔ ReadRecord ops h i r z := by
  constructor
  · intro ok
    obtain ⟨⟨size,_⟩,count,ok⟩ := Assign.bind_some_iff.mp ok
    cases size with
    | normal n =>
      obtain ⟨⟨test,_⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
      cases test with
      | normal _ =>
        obtain ⟨⟨generate,_⟩,second,ok⟩ := Assign.bind_some_iff.mp ok
        cases generate with
        | normal _ =>
          cases ok
          exact ⟨rfl,_,_,size_iff.mp count,method_iff.mp first,method_iff.mp second⟩
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨rfl,_,_,count,first,second⟩
    exact Assign.bind_some_iff.mpr ⟨_,size_iff.mpr count,Assign.bind_some_iff.mpr
      ⟨_,method_iff.mpr first,Assign.bind_some_iff.mpr ⟨_,method_iff.mpr second,rfl⟩⟩⟩

theorem not_callable {v : Value} (got : ops.read h i k = some (.normal v,t))
    (no : ∀ j, v = .object j → ops.callable t j = false) :
    readMethod ops h i k = some (.typeError,t) := by
  rw [readMethod,got]
  cases v with
  | object j =>
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [no j rfl];rfl
  | _ => rfl

theorem nan_error (got : ops.read h i sizeKey = some (.normal raw,t))
    (number : ops.number t raw = some (.normal .nan,u)) :
    record ops h (.object i) = some (.typeError,u) := by
  rw [record,readSize,got]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [number];rfl

theorem conversion_failed (got : ops.read h i sizeKey = some (.normal raw,t))
    (number : ops.number t raw = some (.typeError,u)) :
    record ops h (.object i) = some (.typeError,u) := by
  rw [record,readSize,got]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [number]

theorem negative_error {j : Nat} {err : Value} (finite : n ≠ .nan)
    (got : ops.read h i sizeKey = some (.normal raw,t))
    (number : ops.number t raw = some (.normal n,u))
    (negative : ArraySearch.truncate n = .negative j)
    (range : ops.range u = (err,z)) :
    record ops h (.object i) = some (.throwValue err,z) := by
  rw [record,readSize,got]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [number]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [sizeValue,ite_eq_right finite,negative,range]

theorem missing_has (size : ReadSize ops h i count t)
    (bad : readMethod ops t i hasKey = some (.typeError,u)) :
    record ops h (.object i) = some (.typeError,u) := by
  rw [record,size_iff.mpr size]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [methods,bad];rfl

theorem missing_keys (size : ReadSize ops h i count t)
    (first : ReadMethod ops t i hasKey j u)
    (bad : readMethod ops u i keysKey = some (.typeError,z)) :
    record ops h (.object i) = some (.typeError,z) := by
  rw [record,size_iff.mpr size]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [methods,method_iff.mpr first]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [bad]

end JsProof.Objects.Keyed
