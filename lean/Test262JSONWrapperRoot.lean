import Test262JSONProbe

/-! Allocate a throwing setter on Object.prototype[""] before
JSON.parse. A regular assignment to a blank child would invoke it.
The root wrapper instead receives an own data member directly. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONWrapper
open Objects
open Values (Text Datum)
open GeneratorMeta (V Store)

def empty := Key.string []
def poison := Descriptor.accessor none (some 2) false false
def parent := ({} : Object).put empty poison

theorem setter_installed :
    Objects.Properties.Applied {} empty {setter := some (some 2)} parent :=
  Objects.Properties.define_iff.mp rfl

def live : Store := ⟨[parent,ModuleJSON.Data.Shape.record.base,
  ModuleJSON.Data.Shape.record.base],()⟩

abbrev State := Heap (Option ObjectId)

def setter : Calls (Option ObjectId) := fun fn _ _ s =>
  if fn = 2 then JSONLive.raised s else (.typeError,s)

theorem assignment_throws {s : State} {i} (base : s.node 0 = some parent)
    (blank : s.node i = some (Reviver.fresh 0)) (v : V) :
    Objects.Set setter s i empty v (.object i) 2 (JSONLive.raised s) :=
  ⟨_,.parent blank rfl rfl (.own base (Object.own_put _ _ _)),.setter⟩

def callback (s : State) (i : ObjectId) (_ : Text) (_ : V) : Option (Outcome (Option ObjectId) V) :=
  match s.extra with
  | none => some (.normal .undef,{s with extra := some i})
  | some _ => none

def world (source : Store) := JSONReviver.ordinary source setter callback

theorem wrapped {source : Store} {d : Datum} :
    Reviver.Both (world source) 64 0 (JSONReviver.initial source (none : Option ObjectId))
      (.primitive d)
      (.normal .undef,⟨source.nodes ++ [Reviver.root 0 (.primitive d)],some source.nodes.length⟩) := by
  apply (Reviver.both_iff (JSONReviver.independent source setter callback)).mp
  let s := JSONReviver.initial source (none : Option ObjectId)
  let wrapper := Reviver.root 0 (.primitive d)
  let t := (s.allocate wrapper).2
  have hit : t.node source.nodes.length = some wrapper := Heap.node_allocate s wrapper
  have read : Get setter t source.nodes.length empty (.object source.nodes.length)
      t.nodes.length (.normal (.primitive d),t) := by
    change Get _ _ _ _ _ (source.nodes ++ [wrapper]).length _
    rw [List.length_append]
    exact ⟨_,.own hit (Object.own_put _ _ _),.data⟩
  rw [Reviver.start]
  change Reviver.run (world source) 64 .es2025 t source.nodes.length [] = _
  rw [Reviver.run]
  change Reviver.thenDo (Objects.get setter t source.nodes.length empty
    (.object source.nodes.length) t.nodes.length) _ = _
  rw [Objects.get_iff.mp read]
  rfl

end JsProof.Test262.JSONWrapper
