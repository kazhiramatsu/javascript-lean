import Test262SuperPoisonRead

/-!
Install the accessor via ToPropertyDescriptor and DefineProperty. Verify
both an existing configurable legacy accessor and an initially absent key.
A direct read or write is an independent control that really triggers the throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperPoison
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout declare)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

def root := Brand.ordinary.prototype
def tagMethod := Delete.initial.nodes.length
def oldGetter := tagMethod + 1
def oldSetter := tagMethod + 2
def poison := tagMethod + 3
def descriptor := tagMethod + 4

def calls (msg : Text) : Calls State := fun fn _ _ h =>
  if decide (fn = poison) then
    let err : Object := {prototype := some (CompoundEnv.initial.nodes.length+1)}
    let (id,t) := h.allocate (err.put (key "message") (.fresh (.primitive (.text msg))))
    (.throwValue (.object id),t)
  else (.throwValue .undef,h)

def hooks (msg : Text) : Objects.Properties.Hooks State where
  call := calls msg
  callable _ fn := decide (fn = poison)

def before (annex : LayoutMode) : World :=
  let h := (Delete.initial.allocate (ObjectBox.functionObject 0)).2
  let h := (h.allocate (ObjectBox.functionObject 0)).2
  let h := (h.allocate (ObjectBox.functionObject 1)).2
  let h := (h.allocate (ObjectBox.functionObject 0)).2
  let attrs : Object := {prototype := some root}
  let h := (h.allocate (attrs.put (key annex.side.key) (.fresh (.object poison)))).2
  let proto := (ObjectBox.prototype .ordinary).put (key "toString")
    (.data (.object tagMethod) true false true)
  let proto := if annex.legacy then
      proto.put Prototypes.legacyKey (.accessor (some oldGetter) (some oldSetter) false true)
    else proto
  h.setNode root proto

def current (annex : LayoutMode) : Descriptor :=
  match annex.side with
  | .get => .accessor (some poison) (if annex.legacy then some oldSetter else none) false annex.legacy
  | .set => .accessor (if annex.legacy then some oldGetter else none) (some poison) false annex.legacy

def ready (annex : LayoutMode) : World :=
  let h := before annex
  match h.node root with
  | some proto => h.setNode root (proto.put Prototypes.legacyKey (current annex))
  | none => h

def Installed (annex : LayoutMode) (msg : Text) :=
  Objects.Properties.defineProperty .object (hooks msg) (before annex) (before annex).nodes.length
    (.object root) Prototypes.legacyKey (.object descriptor) = some (.normal (.object root),ready annex)

theorem installed (annex : LayoutMode) (msg : Text) : Installed annex msg := by
  rcases annex with ⟨legacy,side⟩; cases legacy <;> cases side <;> rfl

theorem defined (annex : LayoutMode) (msg : Text) :
    ∃ d t source target, Objects.Properties.toDescriptor (hooks msg) (before annex)
      (before annex).nodes.length (.object descriptor) = some (.normal d,t) ∧
      d.valid = true ∧ t.node root = some source ∧
      Objects.Properties.Applied source Prototypes.legacyKey d target ∧
      (ready annex).node root = some target ∧ ready annex = t.setNode root target :=
  Objects.Properties.successful_definition (installed annex msg)

theorem active_get (annex : Bool) (msg : Text) (self : V) :
    ∃ id t, Get (calls msg) (ready ⟨annex,.get⟩) root Prototypes.legacyKey self
      (ready ⟨annex,.get⟩).nodes.length (.throwValue (.object id),t) ∧
      ObjectBox.read t id (key "message") = some (.primitive (.text msg)) := by
  let h := ready ⟨annex,.get⟩
  let err : Object := {prototype := some (CompoundEnv.initial.nodes.length+1)}
  let final := (h.allocate (err.put (key "message") (.fresh (.primitive (.text msg))))).2
  refine ⟨h.nodes.length,final,get_iff.mpr ?_,?_⟩ <;> cases annex <;> rfl

theorem active_set (annex : Bool) (msg : Text) (self value : V) :
    ∃ id t, Objects.Set (calls msg) (ready ⟨annex,.set⟩) root Prototypes.legacyKey value self
      (ready ⟨annex,.set⟩).nodes.length (.throwValue (.object id),t) ∧
      ObjectBox.read t id (key "message") = some (.primitive (.text msg)) := by
  let h := ready ⟨annex,.set⟩
  let err : Object := {prototype := some (CompoundEnv.initial.nodes.length+1)}
  let final := (h.allocate (err.put (key "message") (.fresh (.primitive (.text msg))))).2
  refine ⟨h.nodes.length,final,Objects.set_iff.mpr ?_,?_⟩ <;> cases annex <;> rfl

def ops (msg : Text) : Hooks State := {CompoundAccess.plain with calls := calls msg}
end JsProof.Test262.SuperPoison
