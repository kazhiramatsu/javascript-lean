import Test262AdditionPrimitiveStore

/-!
Get and Call are distinct effects. The conversion uses no preferred type, which supplies the default hint. An undefined method permits ordinary valueOf and toString fallback before the next operand. All calculations use the shared compound addition semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AdditionPrimitive
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken)

def readHook (h : Store) (i : ObjectId) : Answer :=
  let t := note h (.access i)
  match h.extra.family with
  | .getter =>
    if i = 4 then fail t
    else (.normal .undef,{t with extra := {t.extra with count := t.extra.count + 1}})
  | .method =>
    let label := if i = 4 then ascii "accessThrower" else ascii "accessCounter"
    closure (note h (.access i) label) i
  | _ => (.throwValue .undef,h)

def getter : Calls State := fun fn self args h =>
  match fn,self,args with
  | 6,.object 4,[] => readHook h 4
  | 7,.object 5,[] => readHook h 5
  | _,_,_ => (.throwValue .undef,h)

def tags : Tagging.Operations State where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k receiver := Objects.get inactive h i k receiver h.nodes.length

def inspect (h : Store) (i : ObjectId) (xs : List V) : Answer :=
  let (id,t) := h.allocate (Arguments.visible 0 xs)
  let captured : Capture := ⟨.object i,id⟩
  let (frame,label) := if i = 4 then ({t.extra with left := some captured},ascii "left")
    else ({t.extra with right := some captured},ascii "right")
  (.normal .undef,note {t with extra := frame} (.own i) label)

def hook (h : Store) (i : ObjectId) (xs : List V) : Option Answer := do
  match h.extra.family with
  | .getter => none
  | .method =>
    if i = 4 then some (fail (note h (.own i)))
    else some (.normal .undef,note h (.own i) (ascii "callCounter"))
  | .inspect => some (inspect h i xs)
  | .outcome => some (.normal h.extra.payload,note h (.own i))

def owner (h : Store) (i : ObjectId) : Option ObjectId :=
  if i = 6 then some 4 else if i = 7 then some 5 else captured h.extra.callbacks i

def dispatch (h : Store) (f self : V) (args : List V) : Option Answer := do
  let .object i := self | none
  let .object id := f | none
  if id = 2 then
    if args = [] then some (.normal self,note h (.valueOf i)) else none
  else if id = 3 then
    if args = [] then Tagging.run tags (note h (.toString i)) self else none
  else if owner h id = some i ∧ args = [defaultHint] then hook h i args else none

def ops : Conversion.Operations State where
  get h i k := Objects.get getter h i k (.object i) h.nodes.length
  callable h
    | .object 2 | .object 3 => true
    | .object id => (owner h id).isSome
    | _ => false
  call := dispatch

def arithmetic : Objects.Compound.Arithmetic State where
  conversion := ops
  symbol := primitive
  numeric := Compound.numeric
  compute := Compound.compute

abbrev add := Objects.Compound.calculate arithmetic .add
abbrev Added := Objects.Compound.Calculated arithmetic .add

theorem addition : add h x y = some out ↔ Added h x y out :=
  Objects.Compound.calculate_iff

theorem Added.unique (a : Added h x y out) (b : Added h x y other) : out = other :=
  Option.some.inj ((addition.mpr a).symm.trans (addition.mpr b))

theorem hint {id i : ObjectId} (actual : id ≠ 2) (other : id ≠ 3)
    (run : dispatch h (.object id) (.object i) args = some out) :
    owner h id = some i ∧ args = [defaultHint] ∧ hook h i args = some out := by
  unfold dispatch at run
  dsimp only at run
  rw [ite_eq_right actual,ite_eq_right other] at run
  split at run
  next checked => exact ⟨checked.1,checked.2,run⟩
  next => contradiction

theorem default_argument : defaultHint = str "default" := rfl

theorem getter_access (f : Family) (access : f = .getter ∨ f = .method) :
    Get getter (initial f) 4 hookKey (.object 4) 1 (readHook (initial f) 4) ∧
    Get getter (initial f) 5 hookKey (.object 5) 1 (readHook (initial f) 5) := by
  cases access with
  | inl eq | inr eq => cases eq; exact ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.AdditionPrimitive
