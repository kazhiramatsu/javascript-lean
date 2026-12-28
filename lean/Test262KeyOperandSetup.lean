import Test262KeyOperandWorld

set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyOperand
open Objects
open Values (Datum Text)

def bindObject (h : World) (name : String) (i : ObjectId) : World :=
  { h with extra := { h.extra with data := (name,i)::h.extra.data } }

def makeMethod (h : World) (b : Body) : Option (ObjectId × World) := do
  if let some x := b.mark then guard ((h.extra.flags.lookup x).isSome)
  let (i,s) := h.allocate (empty proto)
  return (i,{ s with extra := { s.extra with functions := (i,b)::s.extra.functions } })

def makeField (h : World) : FieldValue → Option (V × World)
  | .scalar x => some (.primitive x,h)
  | .function b => do
    let (i,t) ← makeMethod h b
    return (.object i,t)

def fields (i : ObjectId) (h : World) : List (Text × FieldValue) → Option World
  | [] => some h
  | (n,e)::rest => do
    guard (n != Assignments.ascii "__proto__")
    let o ← h.node i
    guard ((o.own (.string n)).isNone)
    let (v,t) ← makeField h e
    fields i (t.setNode i (o.put (.string n) (.fresh v))) rest

def write (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set noAccessors h i k v (.object i) h.nodes.length | none
  return t

def initializeOne (h : World) : Setup → Option World
  | .record x xs => do
    let (i,t) := h.allocate (empty proto)
    return bindObject (← fields i t xs) x i
  | .marker x =>
    some { h with extra := { h.extra with flags := (x,false)::h.extra.flags } }
  | .closure x =>
    let (p,t) := h.allocate (empty proto)
    let fn := (empty proto).put DescriptorScripts.prototypeKey (.data (.object p) true false false)
    let (i,s) := t.allocate fn
    some { s with extra := { s.extra with constructors := (x,i)::s.extra.constructors } }
  | .inherit x y => do
    let id ← h.extra.constructors.lookup x
    let parent ← h.extra.data.lookup y
    write h id DescriptorScripts.prototypeKey (.object parent)
  | .construct x ctor => do
    let id ← h.extra.constructors.lookup ctor
    let some (.object parent) := lookup h id DescriptorScripts.prototypeKey | none
    let (i,s) := h.allocate (empty parent)
    return bindObject s x i
  | .write x k b => do
    guard (Key.string k == Conversion.toStringKey || Key.string k == Conversion.valueOfKey)
    let i ← h.extra.data.lookup x
    let (fn,t) ← makeMethod h b
    write t i (.string k) (.object fn)

def build (h : World) : List Setup → Option World
  | [] => some h
  | x::xs => do build (← initializeOne h x) xs

theorem written {h s i k v} (ok : write h i k v = some s) :
    Objects.Set noAccessors h i k v (.object i) h.nodes.length (.normal true,s) := by
  unfold write at ok
  obtain ⟨⟨a,t⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases a with
  | normal b => cases b <;> cases ok; exact Objects.set_iff.mpr ran
  | typeError | throwValue => cases ok

theorem constructed {x c h s} (ok : initializeOne h (.construct x c) = some s) :
    ∃ id parent, h.extra.constructors.lookup c = some id ∧
      lookup h id DescriptorScripts.prototypeKey = some (.object parent) ∧
      s = bindObject (h.allocate (empty parent)).2 x h.nodes.length := by
  unfold initializeOne at ok
  obtain ⟨id,hit,ok⟩ := Assign.bind_some_iff.mp ok
  cases find : lookup h id DescriptorScripts.prototypeKey with
  | none => rw [find] at ok; cases ok
  | some v =>
    rw [find] at ok
    cases v with
    | primitive | symbol => cases ok
    | object parent => cases ok; exact ⟨id,parent,hit,find,rfl⟩

end JsProof.Test262.KeyOperand
