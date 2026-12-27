import Test262KeyedRecordRealm

/-!
The conversion hook reads and updates a numeric lexical counter in
the same heap. The raw value then passes through ToPrimitive with the
number hint and the shared numeric codec. An unavailable getter is
unsupported rather than a fabricated exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)

def readData (h : World) (i : ObjectId) (k : Key) : Option (Outcome ObjectBox.State V) := do
  return (.normal (← ObjectBox.read h i k),h)

def counter (h : World) : Option Nat := do
  let .primitive (.number v) ← ObjectBox.lookup h "coercionCalls" | none
  let .natural n := ArraySearch.truncate v | none
  guard (decide (v = .ofNat n ∧ n+1 < 2^53))
  return n

def convertCall (h : World) (fn self : V) (args : List V) :
    Option (Outcome ObjectBox.State V) := do
  let .object id := fn | none
  let .object i := self | none
  guard args.isEmpty
  KeyedTable.verifyRead h i Conversion.valueOfKey fn
  let v ← ObjectBox.functionResult h id
  let n ← counter h
  return (.normal v,ObjectBox.put h "coercionCalls" (.primitive (.number (.ofNat (n+1)))))

def conversion : Conversion.Operations ObjectBox.State where
  get := readData
  callable h | .object i => callable h i
             | _ => false
  call := convertCall

def numeric : Strings.Ops ObjectBox.State where
  codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
  conversion := conversion
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def rangeError (h : World) : V × World :=
  let (id,h) := h.allocate KeyedTable.object
  (.object id,h)

def ops : Keyed.RecordOps ObjectBox.State where
  read := readData
  number := Strings.toNumber numeric
  callable := callable
  range := rangeError

def input (s : State) : Input → V × State
  | .ordinary v => (.primitive v,s)
  | .object =>
    let (id,h) := s.heap.allocate KeyedTable.object
    (.object id,s.update h)
  | .coercion d =>
    let (fn,h) := ObjectBox.generated s.heap (.primitive d)
    let (v,h) := ObjectBox.literalObject h [(Conversion.valueOfKey,fn)]
    (v,s.update h)

def write (s : State) (x : String) (k : Property) (v : Input) : Option State := do
  let i ← KeyedTable.bound s.data x
  guard (s.shapes.contains i)
  let (rhs,t) := input s v
  t.assign i k.key rhs

def Written (s : State) (x : String) (k : Property) (v : Input) (z : State) :=
  ∃ i rhs t, ObjectBox.lookup s.heap x = some (.object i) ∧ s.shapes.contains i = true ∧
    input s v = (rhs,t) ∧ Assigned t i k.key rhs z

variable {s z : State} {h t : World} {x : String} {k : Property} {v : Input}
  {m : V} {out : Outcome ObjectBox.State Number}

theorem write_iff : write s x k v = some z ↔ Written s x k v z := by
  constructor
  · intro ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨_,shape,ok⟩ := unpack ok
    exact ⟨_,_,_,KeyedTable.bound_iff.mp bound,guarded shape,rfl,assign_iff.mp ok⟩
  · rintro ⟨_,_,_,bound,shape,made,ok⟩
    refine repack (KeyedTable.bound_iff.mpr bound) (repack (x := ()) (by rw [shape];rfl) ?_)
    rw [made]
    exact assign_iff.mpr ok

theorem conversion_iff : ops.number h m = some out ↔
    Strings.Coerced numeric h m .number numeric.codec.asNumber out := Strings.coerce_iff

theorem data_iff {i : ObjectId} {key : Key} :
    readData h i key = some (.normal m,t) ↔ ClassBoxed.Data h i key m ∧ t = h := by
  constructor
  · intro ok
    obtain ⟨_,found,done⟩ := unpack ok
    cases done;exact ⟨ClassBoxed.data_iff.mp found,rfl⟩
  · rintro ⟨found,rfl⟩;exact repack found.1 rfl

theorem incremented {id i : ObjectId} {args : List V}
    (ok : convertCall h (.object id) (.object i) args = some (.normal m,t)) :
    args = [] ∧ ClassBoxed.Data h i Conversion.valueOfKey (.object id) ∧
      ObjectBox.functionResult h id = some m ∧
      ∃ n, counter h = some n ∧
        t = ObjectBox.put h "coercionCalls" (.primitive (.number (.ofNat (n+1)))) := by
  obtain ⟨_,empty,ok⟩ := unpack ok
  obtain ⟨_,read,ok⟩ := unpack ok
  obtain ⟨_,result,ok⟩ := unpack ok
  obtain ⟨_,n,done⟩ := unpack ok
  cases done
  exact ⟨List.isEmpty_iff.mp (guarded empty),KeyedTable.verify_iff.mp read,result,_,n,rfl⟩
end JsProof.Test262.KeyedRecord
