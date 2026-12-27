import Test262BoxedBrand
import ObjectLineage

/-! A projection of a fresh realm onto the three wrapper prototypes,
the ordinary Object and Date prototypes, and their relevant methods.
Only non-index property access is permitted on boxed strings. Date
observations are independent of the supplied current time. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.BoxedBrand
open Objects
open PrimitiveHome (key)
open Values (Datum Number)

def Family.proto : Family → ObjectId
  | .boolean => 2
  | .number => 3
  | .string => 4

def Family.ctor : Family → ObjectId
  | .boolean => 17
  | .number => 18
  | .string => 19

def Method.id : Method → ObjectId
  | .booleanText => 8
  | .booleanValue => 9
  | .numberValue => 11
  | .stringText => 12
  | .stringValue => 13

def link (i : ObjectId) : Descriptor := .data (.object i) true false true

def parent (base : Option ObjectId) (first : ObjectId) : Object :=
  {prototype := base,properties :=
    [(key "toString",link first),(key "valueOf",link (first+1))]}

def globalNode : Object :=
  {prototype := some 0,properties := [(key "Object",link 16),(key "Boolean",link 17),
    (key "Number",link 18),(key "String",link 19),(key "Date",link 20)]}

def constructorNode (i : ObjectId) : Object :=
  {properties := [(key "prototype",.data (.object i) false false false)]}

def familyNode (f : Family) : Object := parent (some 0) (2*f.proto + 4)

def nodes : List Object :=
  [ parent none 6, globalNode, familyNode .boolean, familyNode .number, familyNode .string,
    parent (some 0) 14, {}, {}, {}, {}, {}, {}, {}, {}, {}, {},
    constructorNode 0, constructorNode 2, constructorNode 3, constructorNode 4, constructorNode 5 ]

def baseSlots : Slots := [(2,.flag false),(3,.number .posZero),(4,.text [])]

structure State where
  slots : Slots
  date : Option Number := none

abbrev World := Heap State
def initial : World := ⟨nodes,{slots := baseSlots}⟩

def Reads (h : World) (i : ObjectId) (name : String) (id : ObjectId) (fuel := 1) : Prop :=
  ∀ call : Calls State, Get call h i (key name) (.object i) fuel (.normal (.object id),h)

theorem binding (f : Family) : Reads initial 1 f.name f.ctor := by
  intro call
  exact ⟨_,.own (d := link f.ctor) (o := globalNode) rfl (by cases f <;> rfl),.data⟩

theorem prototype (f : Family) : Reads initial f.ctor "prototype" f.proto := by
  intro call
  exact ⟨_,.own (d := .data (.object f.proto) false false false)
    (o := constructorNode f.proto) (by cases f <;> rfl) rfl,.data⟩

theorem home (f : Family) : initial.node f.proto = some (familyNode f) := by cases f <;> rfl

theorem own (m : Method) : (familyNode m.family).own (key m.name) = some (link m.id) := by
  cases m <;> rfl

theorem method (m : Method) : Reads initial m.family.proto m.name m.id := by
  intro call
  exact ⟨_,.own (home m.family) (own m),.data⟩

structure Linked (m : Method) : Prop where
  resolve : Reads initial 1 m.family.name m.family.ctor
  prototype : Reads initial m.family.ctor "prototype" m.family.proto
  function : Reads initial m.family.proto m.name m.id

theorem linked (m : Method) : Linked m := ⟨binding _,prototype _,method m⟩

def Family.zero : Family → Datum
  | .boolean => .flag false
  | .number => .number .posZero
  | .string => .text []

theorem prototype_slot (f : Family) : ThisValue f baseSlots (.object f.proto) f.zero :=
  .boxed (by cases f <;> rfl) (by cases f <;> rfl)

-- A caught TypeError is observed through its prototype chain in
-- the same realm. Only this projected path is used by instanceof.
def errorPrototype : Object := {}
def errorNode : Object := {prototype := some 0}
def errors : Heap Unit := ⟨[errorPrototype,constructorNode 0,errorNode],()⟩

def TypeErrorWitness : Prop :=
  (∀ call : Calls Unit, Get call errors 1 (key "prototype") (.object 1) 1 (.normal (.object 0),errors)) ∧
  Lineage.contains errors 2 0 = some true

theorem type_error_instance : TypeErrorWitness :=
  ⟨fun _ => ⟨_,.own (o := constructorNode 0) (d := .data (.object 0) false false false) rfl rfl,.data⟩,
   rfl⟩

end JsProof.Test262.BoxedBrand
