import Test262ClassCall

/- Default constructors and class evaluation in ECMA-262 (2025),
   7.3.32–33 and 15.7.14. Computed names, explicit constructors, static
   blocks and user-modified intrinsics are outside this profile. The
   Object.prototype and Function.prototype tails cannot supply a successful
   user-defined method. A missing public method is unsupported. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

abbrev Initialized := Outcome Memory Unit

def addMethods (receiver owner : ObjectId) (h : Store) :
    List (String × Slot) → Initialized
  | [] => (.normal (),h)
  | (label,slot)::rest =>
    let out := install h ⟨receiver,owner,label⟩ slot
    match out.1 with
    | .normal _ => addMethods receiver owner out.2 rest
    | .typeError => (.typeError,out.2)
    | .throwValue v => (.throwValue v,out.2)

def defineField (receiver owner : ObjectId) (field : Field) (value : Datum) (h : Store) :
    Option Initialized := do
  if field.hidden then return install h ⟨receiver,owner,field.name⟩ (.field value)
  let next ← define h receiver field.name (.fresh (.primitive value))
  return (.normal (),next)

def initFields (f : Apply) (receiver owner : ObjectId) (h : Store) :
    List Field → Option Initialized
  | [] => some (.normal (),h)
  | field::rest => do
    let out ← perform f h ⟨owner,receiver,.undef⟩ field.init
    out.bind fun v next => do
      let done ← defineField receiver owner field v next
      done.bind fun _ final => initFields f receiver owner final rest

def initLayer (f : Apply) (receiver : ObjectId) (h : Store) (layer : Layer) :
    Option Initialized :=
  (addMethods receiver layer.owner h layer.methods).bind fun _ next =>
    initFields f receiver layer.owner next layer.fields

-- In a hierarchy with default constructors, the initial allocation uses
-- the most-derived prototype. Each base layer finishes before the next
-- derived layer starts. An exception stops the chain at the failing layer.
def initializeAll (f : Apply) (receiver : ObjectId) (h : Store) :
    List Layer → Option Initialized
  | [] => some (.normal (),h)
  | layer::rest => do
    let done ← initLayer f receiver h layer
    done.bind fun _ next => initializeAll f receiver next rest

def construct (f : Apply) (h : Store) (name : String) : Option (Outcome Memory ObjectId) := do
  let cls ← lookup name h.extra.classes
  let (receiver,next) := h.allocate {prototype := some cls.proto}
  let result ← initializeAll f receiver next cls.layers
  return result.map (fun _ => receiver)

-- All public methods are installed while evaluating the class. Private
-- methods are saved by identity for later installation on each receiver.
structure Layout where
  ctor : ObjectId
  proto : ObjectId
  perClass : Layer
  perInstance : Layer
  deriving Repr

def Layout.start (ctor proto : ObjectId) : Layout :=
  ⟨ctor,proto,{owner := ctor},{owner := ctor}⟩

def Layout.update (layout : Layout) (flag : Bool) (change : Layer → Layer) : Layout :=
  if flag then {layout with perClass := change layout.perClass}
  else {layout with perInstance := change layout.perInstance}

def allocateCode (owner : ObjectId) (body : Body) (h : Store) : ObjectId × Store :=
  let (id,next) := h.allocate {}
  (id,{next with extra := {next.extra with functions := (id,⟨owner,body⟩)::next.extra.functions}})

-- Generator methods are separate from ordinary methods. Calling one
-- cannot accidentally evaluate its body through applyCode.
def allocateGenerator (owner : ObjectId) (body : GeneratorBody) (h : Store) : ObjectId × Store :=
  let (id,next) := h.allocate {}
  let methods := (id,(owner,body))::next.extra.generators
  (id,{next with extra := {next.extra with generators := methods}})

-- Accessor pairs share one private name. A second definition can
-- supply the other half without moving the original entry.
def combine : Slot → Slot → Option Slot
  | .getter g, .setter s | .setter s, .getter g => some (.accessor g s)
  | _, _ => none

def mergeSlot (name : String) (slot : Slot) : List (String × Slot) → Option (List (String × Slot))
  | [] => some [(name,slot)]
  | (prior,old)::rest => do
    if name = prior then return (prior,← combine old slot)::rest
    return (prior,old)::(← mergeSlot name slot rest)

def Layout.add (layout : Layout) (h : Store) (e : Element) : Option (Layout × Store) :=
  match e.member with
  | .field field =>
    some (layout.update e.isStatic (fun l => {l with fields := l.fields ++ [field]}),h)
  | .generator name body => do
    let (id,next) := allocateGenerator layout.ctor body h
    let target := if e.isStatic then layout.ctor else layout.proto
    let final ← define next target name (.data (.object id) true false true)
    return (layout,final)
  | .method name kind body => do
    let (id,next) := allocateCode layout.ctor body h
    let slot := match kind with
      | .ordinary => none
      | .hidden => some (Slot.method id)
      | .getter => some (Slot.getter id)
      | .setter => some (Slot.setter id)
    if let some s := slot then
      let target := if e.isStatic then layout.perClass else layout.perInstance
      let methods ← mergeSlot name s target.methods
      return (layout.update e.isStatic (fun l => {l with methods}),next)
    let target := if e.isStatic then layout.ctor else layout.proto
    let final ← define next target name (.data (.object id) true false true)
    return (layout,final)

def Layout.build (layout : Layout) (h : Store) : List Element → Option (Layout × Store)
  | [] => some (layout,h)
  | e::es => do
    let (after,next) ← layout.add h e
    after.build next es

def links (h : Store) (parent : Option Installed) : Option (Layout × Store) := do
  let (ctor,next) := h.allocate {prototype := parent.map Installed.ctor}
  let (proto,next) := next.allocate {prototype := parent.map Installed.proto}
  let next ← define next ctor "prototype" (.data (.object proto) false false false)
  let next ← define next proto "constructor" (.data (.object ctor) true false true)
  return (Layout.start ctor proto,next)

def inherited : Option Installed → List Layer
  | none => []
  | some p => p.layers

def declare (f : Apply) (h : Store) (cls : ClassDecl) : Option Initialized := do
  let parent ← match cls.parent with
    | none => some none
    | some p => (lookup p h.extra.classes).map some
  let (layout,next) ← links h parent
  let (layout,next) ← layout.build next cls.members
  let installed : Installed := ⟨layout.ctor,layout.proto,inherited parent ++ [layout.perInstance]⟩
  let final := {next with extra := {next.extra with classes := (cls.name,installed)::next.extra.classes}}
  initLayer f layout.ctor final layout.perClass

def declarations (f : Apply) (h : Store) : List ClassDecl → Option Initialized
  | [] => some (.normal (),h)
  | c::cs => do
    let out ← declare f h c
    out.bind fun _ next => declarations f next cs

theorem methods_first (f : Apply) (receiver : ObjectId) (h h' : Store) (layer : Layer)
    (done : addMethods receiver layer.owner h layer.methods = (.normal (),h')) :
    initLayer f receiver h layer = initFields f receiver layer.owner h' layer.fields := by
  rw [initLayer,done]
  rfl

theorem field_exception (f : Apply) (o c : ObjectId) (h h' : Store) (field : Field)
    (rest : List Field) (failed : perform f h ⟨c,o,.undef⟩ field.init = some (.typeError,h')) :
    initFields f o c h (field::rest) = some (.typeError,h') := by
  simp only [initFields,failed]
  rfl

theorem base_success (f : Apply) (o : ObjectId) (h h' : Store) (base : Layer)
    (derived : List Layer) (done : initLayer f o h base = some (.normal (),h')) :
    initializeAll f o h (base::derived) = initializeAll f o h' derived := by
  simp only [initializeAll,done]
  rfl

theorem base_exception (f : Apply) (o : ObjectId) (h h' : Store) (base : Layer)
    (derived : List Layer) (failed : initLayer f o h base = some (.typeError,h')) :
    initializeAll f o h (base::derived) = some (.typeError,h') := by
  simp only [initializeAll,failed]
  rfl

theorem receiver_prototype (h : Store) (cls : Installed) :
    (h.allocate {prototype := some cls.proto}).2.node h.nodes.length =
      some {prototype := some cls.proto} :=
  Heap.node_allocate h _

end JsProof.Test262.Classes
