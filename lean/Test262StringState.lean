import ObjectStringPositionLaws
import Test262BoxedMethod
import ObjectArrayCreate

/-! Closed arguments and state shared by the String.prototype profiles.
Only the properties observable by these conversion paths are retained.
User methods close over a named mutable counter. A call may increment
it even when the method then throws. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringScripts
open Objects
open Values (Datum Text Number)
open PrimitiveHome (key)
open BoxedBrand (link)

inductive Atom where
  | datum (d : Datum)
  | symbol (description : Option Datum)
  deriving Repr, Lean.ToExpr

inductive Simple where
  | atom (x : Atom)
  | boxed (x : Atom)
  | array (element : Option Datum)
  | bare (nullPrototype : Bool)
  deriving Repr, Lean.ToExpr

inductive Exit where
  | give (x : Simple)
  | raise
  deriving Repr, Lean.ToExpr

structure Body where
  tick : Option String
  exit : Exit
  deriving Repr, Lean.ToExpr

inductive Member where
  | datum (d : Datum)
  | method (body : Body)
  deriving Repr, Lean.ToExpr

inductive Argument where
  | simple (x : Simple)
  | object (entries : List (Key × Member))
  | name (id : String)
  deriving Repr, Lean.ToExpr

structure Binding where
  name : String
  value : Objects.Value
  counter : Bool
  deriving Repr, Lean.ToExpr

structure State where
  locals : List Binding := []
  bodies : List (ObjectId × Body) := []
  arrays : List (ObjectId × Option Datum) := []
  wrappers : List (ObjectId × Objects.Value) := []
  ticks : List String := []
  issued : Nat := 0
  deriving Repr, Lean.ToExpr

abbrev World := Heap State
abbrev Eval (α : Type) := World → Option (α × World)

def codec : Strings.Codec := ⟨NumberText.render,BigIntWidth.decimal,NumericText.toNumber⟩
def matchKey := Key.symbol Symbols.Constant.matching.id
def primitiveKey := Key.symbol Symbols.Constant.toPrimitive.id

def proto (i : ObjectId) (ps : List (Key × Descriptor) := []) : Object :=
  {prototype := some i,properties := ps}

def boxPrototype (id : ObjectId) (ps : List (Key × Descriptor) := []) : Object :=
  proto 0 ([(Conversion.valueOfKey,link (id+1)),(Conversion.toStringKey,link (id+2))] ++ ps)

def initial : World :=
  ⟨[{properties := [(Conversion.valueOfKey,link 2),(Conversion.toStringKey,link 3)]},
     proto 0 [(Conversion.toStringKey,link 4)],{},{},{},{},
     proto 0 [(key "constructor",link 5)],
     boxPrototype 7,{},{},boxPrototype 10,{},{},boxPrototype 13,{},{},
     boxPrototype 16,{},{},boxPrototype 19 [(primitiveKey,.data (.object 22) false false true)],
     {},{},{}],{}⟩

def wrapperPrototype : Objects.Value → Option ObjectId
  | .primitive (.flag _) => some 7
  | .primitive (.number _) => some 10
  | .primitive (.text _) => some 13
  | .primitive (.big _) => some 16
  | .symbol _ => some 19
  | _ => none

def fresh (h : World) (o : Object) : Objects.Value × World :=
  let (i,t) := h.allocate o
  (.object i,t)

def atom : Atom → Eval Objects.Value
  | .datum x => fun h => some (.primitive x,h)
  | .symbol description => fun h => do
    if let some d := description then
      let _ ← codec.render d
    return (.symbol (13+h.extra.issued),{h with extra.issued := h.extra.issued+1})

def simple : Simple → Eval Objects.Value
  | .atom x => atom x
  | .boxed x => fun h => do
    let (v,t) ← atom x h
    if Strings.nullish v then return fresh t (proto 0)
    let (i,u) := t.allocate (proto (← wrapperPrototype v))
    return (.object i,{u with extra.wrappers := (i,v) :: u.extra.wrappers})
  | .bare nullPrototype => fun h => some (fresh h (if nullPrototype then {} else proto 0))
  | .array entry => fun h => do
    let slots := match entry with
      | none => []
      | some d => [some (Objects.Value.primitive d)]
    let (i,t) := h.allocate (← Arrays.literal (some 1) slots)
    return (.object i,{t with extra.arrays := (i,entry) :: h.extra.arrays})

def State.binding (s : State) (name : String) :=
  s.locals.find? (fun b => b.name == name)

def State.count (s : State) (name : String) := (s.ticks.filter (· == name)).length

def State.read (s : State) (name : String) : Option Objects.Value := do
  let b ← s.binding name
  if b.counter then
    guard (s.count name ≤ 9007199254740991)
    return .primitive (.number (.ofNat (s.count name)))
  return b.value

def field : Member → Eval Descriptor
  | .datum d => fun h => some (.fresh (.primitive d),h)
  | .method body => fun h =>
    let (i,t) := h.allocate {}
    some (.fresh (.object i),{t with extra.bodies := (i,body) :: h.extra.bodies})

def fields (o : Object) : List (Key × Member) → Eval Object
  | [] => fun h => some (o,h)
  | (k,x) :: tail => fun h => do
    guard (o.own k = none)
    let (d,t) ← field x h
    fields (o.put k d) tail t

def evaluate : Argument → Eval Objects.Value
  | .simple x => simple x
  | .name id => fun h => do return (← h.extra.read id,h)
  | .object entries => fun h => do
    let (o,t) ← fields (proto 0) entries h
    return fresh t o

def arguments : List Argument → Eval (List Objects.Value)
  | [] => fun h => some ([],h)
  | x :: xs => fun h => do
    let (v,t) ← evaluate x h
    let (vs,u) ← arguments xs t
    return (v :: vs,u)

inductive Arguments : List Argument → World → List Objects.Value → World → Prop where
  | nil : Arguments [] h [] h
  | cons : evaluate x h = some (v,t) → Arguments xs t vs u → Arguments (x :: xs) h (v :: vs) u

theorem arguments_iff : arguments xs h = some (vs,t) ↔ Arguments xs h vs t := by
  constructor
  · intro done
    induction xs generalizing h vs with
    | nil => cases done;exact .nil
    | cons x xs ih =>
      obtain ⟨⟨v,u⟩,first,rest⟩ := Assign.bind_some_iff.mp done
      obtain ⟨⟨more,r⟩,next,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact .cons first (ih next)
  · intro evaluated
    induction evaluated with
    | nil => rfl
    | cons first _ ih => simp only [arguments,first,ih,Bind.bind,Option.bind];rfl

end JsProof.Test262.StringScripts
