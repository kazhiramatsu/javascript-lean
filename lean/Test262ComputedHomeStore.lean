import Test262ComputedHomeSyntax

/-!
The ordinary objects and method closures exist before the prototype changes. Each method retains its lexical home. Its parent object is resolved later.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedHome
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open ComputedAccess (fold Steps fold_iff)

abbrev V := Objects.Value

def methodName : Text := [109]
def methodKey : Key := .string methodName

structure Event where
  home : ObjectId
  receiver : V
  method : ObjectId
  arguments : List V
  deriving Repr, DecidableEq

inductive Code where
  | parent (body : Parent)
  | entry (home : ObjectId) (form : Form) (first : Text)
  deriving Repr

structure State where
  code : List (ObjectId × Code) := []
  cell : Option Text := none
  trace : List Event := []
  valid : Bool := true
  deriving Repr

abbrev Store := Heap State

def allocate (h : Store) (code : Code) : ObjectId × Store :=
  let (id,next) := h.allocate {}
  (id,{next with extra := {next.extra with code := (id,code)::next.extra.code}})

def put (h : Store) (object : ObjectId) (key : Key) (fields : Fields) : Option Store := do
  let o ← h.node object
  let o ← Objects.Properties.define o key fields
  pure (h.setNode object o)

def install (home : ObjectId) (h : Store) (e : Entry) : Option Store := do
  let key ← e.name.evaluate ⟨true,false⟩
  let (id,h) := allocate h (.entry home e.form e.first)
  let fields := match e.form with
    | .getter => ComputedAccess.accessor false true id
    | .setter => ComputedAccess.accessor true true id
    | .method => Fields.full (.fresh (.object id))
  put h home key fields

def initial : Store := {extra := {},nodes := [{}]}

def fresh : Object := {prototype := some 0}

def objects (p : Program) : Option (ObjectId × ObjectId × Store) := do
  let (proto,h) := initial.allocate fresh
  let (id,h) := allocate h (.parent p.parent)
  let h ← put h proto methodKey (.full (.fresh (.object id)))
  let (home,h) := h.allocate fresh
  let ready ← fold (install home) h p.entries
  pure (home,proto,ready)

def bindPrototype (h : Store) (home proto : ObjectId) : Option Store := do
  let (.normal true,t) ← Objects.Prototypes.set h home (some proto) | none
  pure t

theorem modified {h home proto t} (ok : bindPrototype h home proto = some t) :
    Objects.Prototypes.Modified h home (some proto) (.normal true,t) := by
  rw [bindPrototype] at ok
  cases changed : Objects.Prototypes.set h home (some proto) with
  | none => rw [changed] at ok; cases ok
  | some pair =>
    obtain ⟨answer,u⟩ := pair
    rw [changed] at ok
    cases answer with
    | normal yes =>
      cases yes with
      | false => cases ok
      | true => cases ok; exact Objects.Prototypes.set_sound changed
    | _ => cases ok

theorem active_parent {h home proto t} (ok : bindPrototype h home proto = some t) :
    ∃ o, t.node home = some o ∧ o.prototype = some proto := by
  cases modified ok with
  | same hit edge => exact ⟨_,hit,edge.symm⟩
  | change hit _ _ _ => exact ⟨_,Objects.Prototypes.replace_hit hit _,rfl⟩

end JsProof.Test262.ComputedHome
