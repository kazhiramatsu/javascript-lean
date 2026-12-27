import Test262TypedArrayIndex

/-! The ordinary projection of a typed array, with a fixed local
representative for the view. The projection only reads fresh property
names. Ordinary lookup preserves the original receiver regardless of
the current backing store, including the detached state. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary
open Objects TypedArrayIndex
open Values (Datum Text)

def inheritedNames : List String :=
  ["constructor","BYTES_PER_ELEMENT","__proto__","hasOwnProperty","isPrototypeOf",
   "propertyIsEnumerable","toLocaleString","toString","valueOf","__defineGetter__",
   "__defineSetter__","__lookupGetter__","__lookupSetter__"] ++
    TypedArrayBrands.entries.map TypedArrayBrands.Entry.key

def available : Key → Bool
  | .symbol _ => true
  | .string units =>
    match units with
    | [] => true
    | c :: _ =>
      if c < 65 then true
      else !(inheritedNames.any (fun s => decide (Assignments.ascii s = units)))

inductive Reference where
  | fixed (key : Key)
  | formal
  deriving Repr, Lean.ToExpr

def Reference.get (arg : Text) : Reference → Key
  | .fixed key => key
  | .formal => .string arg

inductive Body where
  | literal (value : Datum)
  | raises
  deriving Repr, Lean.ToExpr, DecidableEq

structure Invocation where
  functionId : ObjectId
  self : Objects.Value
  args : List Objects.Value
  deriving Repr, Lean.ToExpr, DecidableEq

structure State where
  detached : Bool := false
  handlers : List (ObjectId × Body) := []
  trace : List Invocation := []
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Store := Heap State
abbrev Result := Outcome State Objects.Value

-- 0 is the view, 1 its concrete prototype and 2 the common prototype.
-- 3 represents a caught Test262Error whose identity never escapes.
def start : Store :=
  ⟨[{prototype := some 1},{prototype := some 2},{},{}],{}⟩

def failure : Objects.Completion Objects.Value := .throwValue (.object 3)
def flag (b : Bool) := Objects.Value.primitive (.flag b)

def call : Calls State := fun id self args h =>
  let out := match h.extra.handlers.find? (fun pair => pair.1 == id) with
    | some (_,.literal value) => Objects.Completion.normal (.primitive value)
    | some (_,.raises) => failure
    | none => .typeError
  (out,{h with extra := {h.extra with trace := h.extra.trace ++ [⟨id,self,args⟩]}})

theorem called (id : ObjectId) (self args) (h : Store) :
    (call id self args h).2.extra.trace = h.extra.trace ++ [⟨id,self,args⟩] ∧
    (call id self args h).2.nodes = h.nodes ∧
    (call id self args h).2.extra.detached = h.extra.detached := ⟨rfl,rfl,rfl⟩

inductive Definition where
  | data (value : Datum) (writable : Option Bool := none)
  | function (setter : Bool) (body : Body)
  deriving Repr, Lean.ToExpr

def prepare (h : Store) : Definition → Objects.Properties.Fields × Store
  | .data value writable => ({value := some (.primitive value),writable},h)
  | .function setter body =>
    let (id,t) := h.allocate {}
    let fields : Objects.Properties.Fields :=
      if setter then {setter := some (some id)} else {getter := some (some id)}
    (fields,{t with extra := {t.extra with handlers := (id,body) :: t.extra.handlers}})

theorem installed (h : Store) (setter : Bool) (body : Body) :
    let (fields,t) := prepare h (.function setter body)
    (if setter then fields.setter else fields.getter) = some (some h.nodes.length) ∧
    t.extra.handlers = (h.nodes.length,body) :: h.extra.handlers ∧
    t.nodes = h.nodes ++ [{}] := by
  cases setter <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.TypedArrayOrdinary
