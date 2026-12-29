import ObjectJSONReviverEdition
import Test262JSONContainerHeap
import ObjectDelete
import ObjectEnumerateOrdinary
import ObjectArrayLength

/-! Specialize to objects created by ParseJSON. Brand information
comes from the original, immutable allocation image. Get, own keys
and descriptor updates use the current heap. The direct array path
admits only changes below length. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReviver
open Objects
open Values (Text)
open GeneratorMeta (V Store)
open Objects.Reviver (Action Ops)

variable {S : Type}

def collect (o : Object) : List Key → List Text
  | [] => []
  | .symbol _ :: rest => collect o rest
  | .string key :: rest =>
    if (o.own (.string key)).any Descriptor.enumerable then key :: collect o rest
    else collect o rest

theorem collected (o : Object) (xs : List Key) :
    (collect o xs).map (fun k => Objects.Value.primitive (.text k)) =
      xs.filterMap (Enumerate.visible o) := by
  induction xs with
  | nil => rfl
  | cons key xs ih =>
    cases key with
    | symbol => exact ih
    | string name =>
      rw [collect,List.filterMap_cons,Enumerate.visible]
      cases keep : (o.own (.string name)).any Descriptor.enumerable with
      | false => exact ih
      | true =>
        change Objects.Value.primitive (.text name) :: _ =
          Objects.Value.primitive (.text name) :: _
        exact congrArg (List.cons _) ih

def objectKeys (s : Heap S) (i : ObjectId) : Option (Outcome S (List Text)) := do
  let o ← s.node i
  return (.normal (collect o o.ownKeys),s)

def arrayTag (source : Store) (s : Heap S) (i : ObjectId) : Option (Outcome S Bool) := do
  let o ← source.node i
  return (.normal (decide (o.prototype = some 1)),s)

theorem array_brand {source : Store} (created : JSONHeap.Created source)
    {i o} (born : source.node i = some o) (s : Heap S) :
    arrayTag source s i = some (.normal true,s) ↔ JSONHeap.ArrayBirth i o := by
  rw [← JSONHeap.array_iff created born,arrayTag,born]
  dsimp only [Option.bind_eq_bind,Option.bind]
  constructor
  · intro hit
    by_cases eq : o.prototype = some 1
    · exact eq
    · rw [decide_eq_false eq] at hit; cases hit
  · intro eq
    rw [decide_eq_true eq]
    rfl

def arrayLength (s : Heap S) (i : ObjectId) : Option (Outcome S Nat) := do
  let o ← s.node i
  let (n,_) ← Arrays.lengthOf o
  guard (n ≤ 4096)
  return (.normal n,s)

def inRange (source : Store) (i : ObjectId) (o : Object) (name : Text) : Bool :=
  match source.node i with
  | none => false
  | some first =>
    if first.prototype = some 1 then
      match Arrays.lengthOf o, (Key.string name).arrayIndex with
      | some (len,_),some k => decide (k < len)
      | _,_ => false
    else true

def data (source : Store) (s : Heap S) (i : ObjectId) (name : Text) (v : V) : Option (Outcome S Bool) := do
  let o ← s.node i
  guard (inRange source i o name)
  match Objects.Properties.define o (.string name) (.full (.fresh v)) with
  | none => return (.normal false,s)
  | some next => return (.normal true,s.setNode i next)

theorem data_result {source : Store} {s : Heap S} {i name v o} (node : s.node i = some o)
    (range : inRange source i o name = true) :
    (data source s i name v = some (.normal false,s) ∧
      Objects.Properties.define o (.string name) (.full (.fresh v)) = none) ∨
    ∃ next, Objects.Properties.Applied o (.string name) (.full (.fresh v)) next ∧
      data source s i name v = some (.normal true,s.setNode i next) := by
  unfold data
  rw [node]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [range]
  cases defn : Objects.Properties.define o (.string name) (.full (.fresh v)) with
  | none => exact .inl ⟨rfl,rfl⟩
  | some after => exact .inr ⟨after,Objects.Properties.define_iff.mp defn,rfl⟩

abbrev Handler (S : Type) := Heap S → ObjectId → Text → V → Action S V

def ordinary (source : Store) (getters : Calls S) (call : Handler S) : Ops S where
  get s i k := Objects.get getters s i (.string k) (.object i) s.nodes.length
  isArray := arrayTag source
  length := arrayLength
  keys := objectKeys
  remove s i k := Deletion.remove s i (.string k)
  createData := data source
  call h i k v _ := call h i k v

theorem independent (source : Store) (getters : Calls S) (call : Handler S) :
    Reviver.Independent (ordinary source getters call) := fun _ _ _ _ _ => rfl

end JsProof.Test262.JSONReviver
