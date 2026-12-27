import Test262SearchEffectsActions

/-! Search and OrdinaryToPrimitive share the same partial Get and heap.
Only ordinary records have user-supplied coercion methods. Their built-in
fallbacks are Object.prototype.valueOf and Object.prototype.toString.
No input can define @@toPrimitive, @@toStringTag or arbitrary methods. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects Values

def read (h : Realm) (receiver : V) : Option Descriptor → Option (Outcome State V)
  | none | some (.accessor none ..) => some (.normal .undef,h)
  | some (.data v ..) => some (.normal v,h)
  | some (.accessor (some id) ..) => user h id receiver

def getProperty (h : Realm) (i : ObjectId) (k : Key) : Option (Outcome State V) :=
  (search h i k h.nodes.length).bind fun hit =>
    read h (.object i) (hit.map Found.descriptor)

-- This total extension is used only to recover the general Get relation
-- on successful executions. No unsupported call is caught as a TypeError.
def total : Calls State := fun id receiver _ h =>
  (user h id receiver).getD (.typeError,h)

def callable (h : Realm) : V → Bool
  | .object id =>
    id == valueOfId || id == ArrayScripts.objectString || (findBody h id).isSome
  | _ => false

def tag := Assignments.ascii "[object Object]"

def applyMethod (h : Realm) (method receiver : V) (args : List V) : Option (Outcome State V) := do
  let .object id := method | none
  guard args.isEmpty
  if id = valueOfId then return (.normal receiver,h)
  if id = ArrayScripts.objectString then return (.normal (.primitive (.text tag)),h)
  user h id receiver

def conversion : Conversion.Operations State :=
  ⟨getProperty,callable,applyMethod⟩

def primitiveOffset (h : Realm) (v : V) : Option (Outcome State ArraySearch.Offset) := do
  match v with
  | .object _ => none
  | .primitive (.text s) =>
    if s = tag then some (.normal (.natural 0),h)
    else lifted h (SearchScripts.convert (project h) v)
  | _ => lifted h (SearchScripts.convert (project h) v)

def numeric (h : Realm) (i : ObjectId) : Option (Outcome State ArraySearch.Offset) :=
  (Conversion.ordinary conversion h i .number).bind fun out =>
    Outcome.bind out fun value t => primitiveOffset t value

def pureObject (h : Realm) (i : ObjectId) : Bool :=
  ArrayScripts.isArray (project h) i || (h.extra.base.wrappers.any fun p => p.1 == i) ||
    i == SearchScripts.Intrinsic.math.id || i == SearchScripts.Intrinsic.json.id

def convert (h : Realm) : V → Option (Outcome State ArraySearch.Offset)
  | .object i =>
    if ordinary h i || i == ArrayScripts.objectProto then numeric h i
    else if pureObject h i then lifted h (SearchScripts.convert (project h) (.object i))
    else none
  | v => primitiveOffset h v

def ops : ArraySearch.Ops State where
  box h v := lifted h (SearchScripts.box (project h) v)
  get := getProperty
  has h i k := (search h i k h.nodes.length).map fun hit => (.normal hit.isSome,h)
  convert := convert

variable {h t : Realm} {out : Outcome State V} {i : ObjectId} {k : Key}
  {v receiver : V} {d : Option Descriptor}

theorem read_sound (ok : read h receiver d = some out) : readDescriptor total h receiver d = out := by
  cases d with
  | none => cases ok; rfl
  | some descriptor =>
    cases descriptor with
    | data => cases ok; rfl
    | accessor getter =>
      cases getter with
      | none => cases ok; rfl
      | some id =>
        change user h id receiver = some out at ok
        change (user h id receiver).getD _ = _
        rw [ok]; rfl

theorem get_sound (ok : ops.get h i k = some out) :
    Get total h i k (.object i) h.nodes.length out := by
  change getProperty h i k = _ at ok
  obtain ⟨hit,found,ran⟩ := Assign.bind_some_iff.mp ok
  rw [get_iff,Objects.get,found]
  exact congrArg some (read_sound ran)

theorem original_receiver {owner getter : ObjectId} {setter : Option ObjectId} {en conf : Bool}
    (selected : search h i k h.nodes.length =
      some (some ⟨owner,.accessor (some getter) setter en conf⟩)) :
    ops.get h i k = user h getter (.object i) := by
  change getProperty h i k = _
  rw [getProperty,selected]
  rfl

theorem numeric_throws (failure : Conversion.Ordinary conversion h i .number (.throwValue v,t)) :
    numeric h i = some (.throwValue v,t) := by
  rw [numeric,failure.run]
  rfl

theorem numeric_iff {result : Outcome State ArraySearch.Offset} :
    numeric h i = some result ↔ ∃ converted,
      Conversion.Ordinary conversion h i .number converted ∧
      Outcome.bind converted (fun value next => primitiveOffset next value) = some result := by
  rw [numeric,Assign.bind_some_iff]
  constructor
  · rintro ⟨converted,ok,rest⟩
    exact ⟨converted,Conversion.ordinary_iff.mp ok,rest⟩
  · rintro ⟨converted,steps,rest⟩
    exact ⟨converted,steps.run,rest⟩

end JsProof.Test262.SearchEffects
