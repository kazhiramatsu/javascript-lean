import Test262StringCreation
import ObjectDelete
import ObjectStringMember
import ObjectTag

/-! Re-read the ordinary properties at each use. Object.prototype
is an immutable intrinsic reference in this language. Wrappers and
String.prototype have [[StringData]]. A borrowed Object toString
uses the ordinary tag algorithm with the original receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringMutation
open Objects
open StringScripts (World State getter)
open PrimitiveHome (key)

def read (h : World) (i : ObjectId) (k : Key) : Option (Objects.Value × World) := do
  let (.normal v,t) ← StringScripts.lookup h i k | none
  pure (v,t)

theorem read_iff :
    read h i k = some (v,t) ↔ Get getter h i k (.object i) 3 (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases c <;> cases rest
    exact get_iff.mpr hit
  · intro hit
    rw [read,StringScripts.lookup_iff.mpr hit];rfl

inductive Source where
  | string
  | prototype
  | objectPrototype
  | localName (name : String)
  deriving Lean.ToExpr

def reference (h : World) : Source → Option (Objects.Value × World)
  | .string => read h 36 (key "String")
  | .objectPrototype => some (.object 0,h)
  | .prototype => do
    let (.object fn,t) ← read h 36 (key "String") | none
    read t fn (key "prototype")
  | .localName name => do
    return (← h.extra.read name,h)

theorem prototype_reads (hit : reference h .prototype = some (v,t)) :
    ∃ i u, Get getter h 36 (key "String") (.object 36) 3 (.normal (.object i),u) ∧
      Get getter u i (key "prototype") (.object i) 3 (.normal v,t) := by
  obtain ⟨⟨x,u⟩,first,rest⟩ := Assign.bind_some_iff.mp hit
  cases x with
  | primitive | symbol => cases rest
  | object i => exact ⟨i,u,read_iff.mp first,read_iff.mp rest⟩

def stringSlot (h : World) (i : ObjectId) :=
  match StringScripts.unbox h 14 i with
  | some (.primitive (.text _)) => true
  | _ => false

theorem from_constructor (boxed : Strings.Creation.Boxed StringCreation.realm h s i t) :
    stringSlot t i = true := by
  rw [stringSlot,StringCreation.boxed_slot boxed]

def tags : Tagging.Operations State where
  realm := StringCreation.boxes
  brands := ⟨fun _ _ => false, fun _ _ => .ordinary⟩
  slots h i := {stringData := stringSlot h i}
  get h i k v := Objects.get getter h i k v 3

def call (h : World) (i : ObjectId) (fn : Objects.Value) :=
  match fn with
  | .object 3 => Tagging.run tags h (.object i)
  | .object 15 => StringScripts.call h fn (.object i) []
  | _ => none

def toStringAt (h : World) (i : ObjectId) := do
  let (fn,t) ← read h i Conversion.toStringKey
  call t i fn

theorem borrowed (fn : Get getter h i Conversion.toStringKey (.object i) 3
    (.normal (.object 3),u)) (ok : toStringAt h i = some out) :
    Tagging.Describes tags u (.object i) out := by
  rw [toStringAt,read_iff.mpr fn] at ok
  exact Tagging.sound ok

theorem ordinary (fn : Get getter h i Conversion.toStringKey (.object i) 3
    (.normal (.object 15),u)) (ok : toStringAt h i = some out) :
    StringScripts.call u (.object 15) (.object i) [] = some out := by
  rw [toStringAt,read_iff.mpr fn] at ok
  exact ok

theorem string_tag (slot : stringSlot h i = true) :
    Tagging.builtin false (tags.slots h i) = Tagging.ascii "String" := by
  change Tagging.builtin false {stringData := stringSlot h i} = _
  rw [slot];rfl

end JsProof.Test262.StringMutation
