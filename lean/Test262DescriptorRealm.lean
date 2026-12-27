import Test262DescriptorRead
import Test262IntrinsicNames
import Test262NumberText
import Test262CallbackValue
import Test262PropertyHelper
import ObjectDefineProperties
import ObjectArrayDescriptor
import ObjectArrayCreate
import ObjectArguments

/-! State shared by the object algorithms and Script callbacks. A binding
lookup always uses the current environment. The inherited methods live on
the distinguished root. Only keys disjoint from omitted intrinsic properties may be observed.
A call outside the body fragment invalidates the whole execution, even
inside an assertion that expects a TypeError. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

structure State where
  locals : List (String × V) := []
  functions : List (ObjectId × Body) := []
  wrappers : List ObjectId := []
  boxed : List (ObjectId × Datum) := []
  errors : List ObjectId := []
  errorPrototype : Option ObjectId := none
  argumentObjects : List ObjectId := []
  inheritsArray : List ObjectId := []
  arrays : List ObjectId := []
  rangeErrors : List ObjectId := []
  -- Reserve symbol zero for the well-known iterator identity.
  symbols : Nat := 1
  arrayValues : Option ObjectId := none
  -- Successful seals and freezes also constrain hidden, non-enumerable
  -- fields. The same id can only gain restrictions later.
  guarantees : List (ObjectId × Integrity.Level) := []
  invalid : Bool := false
  deriving Repr, Lean.ToExpr

abbrev Store := Heap State

def root : ObjectId := 0
def normalObject : Object := { prototype := some root }
def fresh : Store := ⟨[{}],{}⟩

def lookup (h : Store) (x : String) : Option V :=
  h.extra.locals.lookup x

def bindName (h : Store) (x : String) (v : V) : Store :=
  { h with extra := { h.extra with locals := (x,v) :: h.extra.locals } }

def reserve (h : Store) (x : String) : Store :=
  if (lookup h x).isSome then h else bindName h x .undef

def declared (h : Store) : Statement → Store
  | .declare x _ | .enumerate x .. => reserve h x
  | _ => h

def initial (p : List Statement) : Store := p.foldl declared fresh

def functionAt (h : Store) (i : ObjectId) : Option Body :=
  h.extra.functions.lookup i

def ordinary (h : Store) (i : ObjectId) : Bool :=
  !(h.extra.argumentObjects.contains i || h.extra.wrappers.contains i || h.extra.arrays.contains i || h.extra.inheritsArray.contains i ||
    (functionAt h i).isSome)

def receiver (h : Store) (v : V) : Option ObjectId := do
  let .object i := v | none
  guard (i < h.nodes.length)
  return i

-- Model a subset of the intrinsic properties explicitly. Other
-- properties can be added if they do not shadow an unmodeled field.
def carriesLength (h : Store) (i : ObjectId) : Bool :=
  h.extra.arrays.contains i || h.extra.inheritsArray.contains i ||
    match h.extra.boxed.lookup i with
    | some (.text _) => true
    | _ => false

-- Local ordinary functions model the prototype data property explicitly.
-- Their intrinsic own names and Function.prototype methods have no entry in
-- the store. Other strings use ordinary property lookup and definition.
def functionKey (s : Text) : Bool :=
  ordinaryName s && !["length","name","arguments","caller","apply","bind","call"].any
    (fun name => s == Assignments.ascii name)

def accessible (h : Store) (i : ObjectId) : Key → Bool
  | .symbol 0 => h.extra.argumentObjects.contains i && h.extra.arrayValues.isSome
  | .symbol _ => true
  | .string s =>
    if ordinary h i then true
    else if h.extra.argumentObjects.contains i then
      ordinaryName s && s != Assignments.ascii "callee"
    else if let some b := functionAt h i then
      match b with
      | .opaqueFunction => false
      | _ => functionKey s
    else (carriesLength h i && s == Assignments.ascii "length") ||
      (h.extra.errors.contains i &&
        (s == Assignments.ascii "message" || s == Assignments.ascii "name")) || freshField s

def allocate (h : Store) (o : Object) : Outcome State V :=
  let (i,t) := h.allocate o
  (.normal (.object i),t)

def prototypeKey := Key.string (Assignments.ascii "prototype")

def functionObject (h : Store) (body : Body) (fn : Object) : Outcome State V :=
  let (i,t) := h.allocate fn
  (.normal (.object i), { t with extra := { t.extra with functions := (i,body) :: t.extra.functions } })

-- Ordinary function expressions have an own writable prototype slot.
-- The constructor backlink is counted by integrity checks although
-- its key is outside ordinaryName. Replacing
-- the slot affects future instances only.
def closure (h : Store) (body : Body) : Outcome State V :=
  match body with
  | .arrowConstant _ | .increment _ => functionObject h body normalObject
  | _ =>
    let ctor : Descriptor := .data (.object (h.nodes.length + 1)) true false true
    let (proto,a) := h.allocate (normalObject.put (.string (Assignments.ascii "constructor")) ctor)
    let fn := normalObject.put prototypeKey (.data (.object proto) true false false)
    functionObject a body fn

def wrap (h : Store) (o : Object := normalObject) : Outcome State V :=
  let (i,t) := h.allocate o
  (.normal (.object i), { t with extra := { t.extra with wrappers := i :: t.extra.wrappers } })

def boxedValue (h : Store) (v : Datum) : Option (Outcome State V) := do
  let o ← Assign.wrapper (fun _ => some root) (.primitive v)
  let (i,t) := h.allocate o
  return (.normal (.object i), { t with extra := { t.extra with
    wrappers := i :: t.extra.wrappers, boxed := (i,v) :: t.extra.boxed } })

def intrinsicString (s : Text) : Descriptor := .data (.primitive (.text s)) true false true

def errorNamed (message : Text) (o : Object) : Object :=
  o.put (.string (Assignments.ascii "message")) (intrinsicString message)

def withErrorPrototype (h : Store) : ObjectId × Store :=
  match h.extra.errorPrototype with
  | some i => (i,h)
  | none =>
    let proto := (errorNamed [] normalObject).put (.string (Assignments.ascii "name"))
      (intrinsicString (Assignments.ascii "Error"))
    let (i,t) := h.allocate proto
    (i,{ t with extra := { t.extra with errorPrototype := some i } })

-- The message passed to Error is an own non-enumerable data property.
-- A later assignment to its inherited name creates an enumerable field.
def errorValue (h : Store) (message : Option Text) : Outcome State V :=
  let (proto,t) := withErrorPrototype h
  let base : Object := { prototype := some proto }
  let o := match message with
    | none => base
    | some s => errorNamed s base
  let (i,u) := t.allocate o
  (.normal (.object i),{ u with extra := { u.extra with
    wrappers := i :: u.extra.wrappers, errors := i :: u.extra.errors } })

def arrayCell : Option Scalar → Option (Option V)
  | none => some none
  | some s => do return some (.primitive (← s.eval))

def array (h : Store) (items : List (Option Scalar)) : Option (Outcome State V) := do
  let values ← items.mapM arrayCell
  let o ← Arrays.literal (some root) values
  let (i,t) := h.allocate o
  return (.normal (.object i),{ t with extra := { t.extra with arrays := i :: t.extra.arrays } })

def actuals (h : Store) (args : List V) : Option (Outcome State V) := do
  guard (args.length ≤ Arrays.maxLength)
  let (i,t) := h.allocate (Arguments.visible root args)
  return (.normal (.object i),{ t with extra := { t.extra with
    argumentObjects := i :: t.extra.argumentObjects } })

def scalarValue (s : Scalar) : Option V := do return .primitive (← s.eval)

def rangeError (h : Store) : Outcome State V :=
  let (i,t) := h.allocate normalObject
  (.throwValue (.object i),{ t with extra := { t.extra with rangeErrors := i :: t.extra.rangeErrors } })

def extendsRoot (h : Store) (i : ObjectId) : Nat → Bool
  | 0 => false
  | n+1 =>
    if i == root then true else
    match (h.node i).bind Object.prototype with
    | some parent => extendsRoot h parent n
    | none => false

-- Only accessor invocation supplies an object receiver. A direct
-- call whose body uses this has no result in this fragment.
def selectedBase (h : Store) (thisValue : V) (x : String) : Option V :=
  if x == "this" then some thisValue else lookup h x

def runBodyAt (h : Store) (thisValue : V) (args : List V) : Body → Option (V × Store)
  | .empty => some (.undef,h)
  | .constant c | .arrowConstant c => do return (.primitive (← c.eval),h)
  | .opaqueFunction => none
  | .returnsArguments => do
    let (.normal v,t) ← actuals h args | none
    return (v,t)
  | .increment x => do
    let .primitive (.number n) ← lookup h x | none
    let next ← CallbackScripts.exactAdd n (.ofNat 1)
    return (.undef,bindName h x (.primitive (.number next)))
  | .read x => do return (← lookup h x,h)
  | .write x => do
    let _ ← lookup h x
    return (.undef,bindName h x (args.head?.getD .undef))
  | .observe x units => do
    let i ← receiver h (← selectedBase h thisValue x)
    guard (accessible h i (.string units))
    let hit ← search h i (.string units) h.nodes.length
    match hit.map Found.descriptor with
    | none | some (.accessor none ..) => return (.undef,h)
    | some (.data v ..) => return (v,h)
    | _ => none
  | .store x units => do
    let i ← receiver h (← selectedBase h thisValue x)
    let k := Key.string units
    guard (accessible h i k)
    guard (!(h.extra.arrays.contains i && (k == Assign.lengthKey || k.arrayIndex.isSome)))
    let hit ← search h i k h.nodes.length
    match hit.map Found.descriptor with
    | none | some (.data _ true ..) =>
      let (.normal true,t) ← writeData h k (args.head?.getD .undef) (.object i) | none
      return (.undef,t)
    | _ => none

def runBody (h : Store) (args : List V) := runBodyAt h .undef args

def invoke : Calls State := fun f thisValue args h =>
  match (functionAt h f).bind (runBodyAt h thisValue args) with
  | some (result,t) => (.normal result,t)
  | none => (.typeError,{ h with extra := { h.extra with invalid := true } })

def hooks : Objects.Properties.Hooks State :=
  ⟨invoke,fun h i => (functionAt h i).isSome⟩

def typeofValue (h : Store) : V → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.flag _) => "boolean"
  | .primitive (.number _) => "number"
  | .primitive (.big _) => "bigint"
  | .primitive (.text _) => "string"
  | .symbol _ => "symbol"
  | .object i => if (functionAt h i).isSome then "function" else "object"

def boolean (b : Bool) : V := .primitive (.flag b)

def strictEq : V → V → Bool
  | .primitive (.number a), .primitive (.number b) => a.strictEqual b
  | x,y => Test262.Properties.same x y

private def digits (z : Int) : Text :=
  (if z < 0 then [45] else []) ++ (Nat.toDigits 10 z.natAbs).map Char.toNat

def numberText (x : Number) : Option Text := NumberText.render x

def primitiveText : Datum → Option Text
  | .text s => some s
  | .undef => some (Assignments.ascii "undefined")
  | .null => some (Assignments.ascii "null")
  | .flag b => some (Assignments.ascii (if b then "true" else "false"))
  | .big z => some (digits z)
  | .number x => numberText x

def asKey : V → Option Key
  | .object _ => none
  | .symbol i => some (.symbol i)
  | .primitive p => do
    let k ← primitiveText p
    guard (ordinaryName k)
    return .string k

-- The only available array keys come from a pristine array with
-- primitive data elements. Accessors or objects need an effectful
-- ToPrimitive and are outside this path. An absent element contributes
-- the empty string because there are no indexed inherited properties.
def joinPart : Option Descriptor → Option Text
  | none | some (.data (.primitive .null) ..) | some (.data (.primitive .undef) ..) => some []
  | some (.data (.primitive v) ..) => primitiveText v
  | _ => none

def joinData (o : Object) (i : Nat) : Nat → Option Text
  | 0 => some []
  | count+1 => do
    let first ← joinPart (o.own (Assign.indexKey i))
    if count = 0 then return first
    return first ++ 44 :: (← joinData o (i+1) count)

def convertObject (h : Store) (i : ObjectId) : Option Datum := do
  if let some value := h.extra.boxed.lookup i then return value
  guard (h.extra.arrays.contains i)
  let obj ← h.node i
  let (len,_) ← Arrays.lengthOf obj
  guard (len ≤ 256)
  return .text (← joinData obj 0 len)

def propertyKey (h : Store) : V → Option Key
  | .object i => do asKey (.primitive (← convertObject h i))
  | v => asKey v

end JsProof.Test262.DescriptorScripts
