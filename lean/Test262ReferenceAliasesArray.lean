import Test262CompoundArithmetic
import ObjectArrayEdit
import ObjectArrayAssign
import ObjectArrayCreate

/-!
A freshly constructed array uses the original Array prototype and its push function. All numeric writes run through array exotic element definitions or exact length replacement. The driver rejects inherited descriptors and accessor branches outside the client profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceAliases
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)

def arrayProto := Brand.array.prototype
def methodId := ObjectBox.initial.nodes.length
def realm : World :=
  let p := (ObjectBox.prototype .array).put (key "push") (.data (.object methodId) true false true)
  let h := ObjectBox.initial.setNode arrayProto p
  let h := (h.allocate (ObjectBox.functionObject 1)).2
  put (put h "items" .undef) "itemsRef" .undef

def normal (h : World) (i : ObjectId) (k : Key) : Option (Outcome State V) := do
  pure (.normal (← ObjectBox.read h i k),h)

def exactLength (x : Values.Number) : Option Nat :=
  if x = .ofNat 3 then some 3 else if x = .ofNat 4 then some 4 else Objects.Arrays.asLength x

theorem exact_length (x : Values.Number) : exactLength x = Objects.Arrays.asLength x := by
  unfold exactLength
  split
  · rename_i eq
    rw [eq]
    exact (Objects.Arrays.asLength_natural (by decide)).symm
  · split
    · rename_i eq
      rw [eq]
      exact (Objects.Arrays.asLength_natural (by decide)).symm
    · rfl

def descriptorLength (o : Object) : Option (Nat × Bool) :=
  match o.own lengthKey with
  | some (.data (.primitive (.number x)) writable false false) =>
    (exactLength x).map fun n => (n,writable)
  | _ => none

theorem descriptor_length (o : Object) : descriptorLength o = Objects.Arrays.lengthOf o := by
  unfold descriptorLength Objects.Arrays.lengthOf
  cases o.own lengthKey with
  | none => rfl
  | some d =>
    cases d with
    | accessor => rfl
    | data v w e c =>
      cases v with
      | object | symbol => rfl
      | primitive p =>
        cases p with
        | number x =>
          cases e <;> cases c
          · exact congrArg (Option.map fun n => (n,w)) (exact_length x)
          · rfl
          · rfl
          · rfl
        | _ => rfl

def convert (h : World) : V → Option (Outcome State Objects.ArraySearch.Offset)
  | .primitive (.number x) => do pure (.normal (.natural (← exactLength x)),h)
  | _ => none

def search : Objects.ArraySearch.Ops State where
  box _ _ := none
  get := normal
  has _ _ _ := none
  convert := convert

/-- Each script either writes an own element, adds an absent index with
no inherited descriptor, or stores an exact, finite array length. -/
def store (h : World) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  guard (h.extra.arrays.contains i)
  let obj ← h.node i
  let (n,w) ← descriptorLength obj
  guard w
  if k = lengthKey then
    let .primitive (.number size) := v | none
    let m ← exactLength size
    let (true,after) := Objects.Arrays.resize obj n m | none
    pure (.normal (),h.setNode i after)
  else
    let some _ := k.arrayIndex | none
    match ← Objects.search h i k h.nodes.length with
    | none => pure ()
    | some ⟨base,.data _ true ..⟩ => guard (base = i)
    | _ => none
    let (true,after) := Objects.Arrays.writeElement obj n w k v | none
    pure (.normal (),h.setNode i after)

def ops : Objects.ArrayEdit.Ops State :=
  ⟨search,fun _ _ _ => none,fun _ _ _ _ => none,store,fun _ _ _ => none⟩

def allocate (h : World) (o : Object) : World :=
  let (i,t) := h.allocate o
  {t with extra := {t.extra with arrays := i::t.extra.arrays}}

def assignArray (h : World) (items : List V) : Option World := do
  let .object p ← ObjectBox.read h Brand.array.ctor (key "prototype") | none
  let o ← Objects.Arrays.construct (some p) items
  pure (put (allocate h o) "items" (.object h.nodes.length))

def Assigned (h : World) (items : List V) (t : World) :=
  ∃ p o, ObjectBox.read h Brand.array.ctor (key "prototype") = some (.object p) ∧
    Objects.Arrays.Constructs (some p) items (some o) ∧
    t = put (allocate h o) "items" (.object h.nodes.length)

theorem assigned_iff : assignArray h items = some t ↔ Assigned h items t := by
  constructor
  · intro ok
    obtain ⟨v,read,ok⟩ := unpack ok
    cases v with
    | object p =>
      obtain ⟨obj,made,eq⟩ := unpack ok
      cases eq
      exact ⟨p,obj,read,Objects.Arrays.construct_iff.mp made,rfl⟩
    | _ => cases ok
  · rintro ⟨p,o,read,made,rfl⟩
    exact repack read (repack made.run rfl)

theorem fresh {h t items} (ok : Assigned h items t) :
    ObjectBox.lookup t "items" = some (.object h.nodes.length) ∧
    ObjectBox.lookup t "itemsRef" = ObjectBox.lookup h "itemsRef" ∧ t.nodes.length = h.nodes.length + 1 := by
  obtain ⟨p,o,_,_,rfl⟩ := ok
  refine ⟨rfl,rfl,?_⟩
  change (h.nodes ++ [o]).length = _
  rw [List.length_append]
  rfl

def alias (h : World) : Option World := do
  pure (put h "itemsRef" (← ObjectBox.lookup h "items"))

def request (i : ObjectId) (v : V) : Objects.ArrayUpdate.Request :=
  ⟨.ends .push,.object i,[v]⟩

def push (h : World) (v : V) : Option (V × World) := do
  let .object i ← ObjectBox.lookup h "items" | none
  guard (ObjectBox.read h i (key "push") = some (.object methodId))
  let (.normal answer,t) ← Objects.ArrayUpdate.invoke ops h (request i v) 2 | none
  pure (answer,t)

theorem pushed {h t v result} (ok : push h v = some (result,t)) :
    ∃ i work, ObjectBox.lookup h "items" = some (.object i) ∧
      ObjectBox.read h i (key "push") = some (.object methodId) ∧
      Objects.ArrayUpdate.Executes ops h (request i v) (.normal result,t) work ∧ work ≤ 2 := by
  obtain ⟨base,bound,ok⟩ := unpack ok
  cases base with
  | object i =>
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨⟨status,w⟩,exec,ok⟩ := unpack ok
    cases status <;> cases ok
    obtain ⟨work,trace,le⟩ := Objects.ArrayUpdate.invoke_iff.mp exec
    rw [guard] at found
    split at found
    · exact ⟨i,work,bound,by assumption,trace,le⟩
    · cases found
  | _ => cases ok

end JsProof.Test262.ReferenceAliases
