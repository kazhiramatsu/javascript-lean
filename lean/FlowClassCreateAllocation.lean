import FlowClassCreation
import FlowClassLinearScope
import FlowClassLinearFallback
import FlowClassSeries
import Test262ObjectCreate

/-! Fresh constructors point their prototype's constructor field back
    to that same function. Locals and registered closures are retained
    across callback allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreate.CreateFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code World
abbrev Answer := Objects.Completion V

def make (o : Object) : Code ObjectId := emit fun h => h.allocate o

theorem make_effect (o h) : effect (make o) h = some (h.allocate o) := by rfl

def object (o : Object) : Code V := (make o).bind fun i => .done (.object i)

theorem object_effect (o h) : effect (object o) h = some (allocate h o) := by rfl

def function (s : State) (fx : Body) : Code V :=
  .read fun h =>
  let id := h.nodes.length
  let fn := (ObjectBox.functionObject fx.arity).put (key "prototype")
    (.data (.object (id + 1)) true false false)
  (make fn).bind fun i =>
  (make (ordinary.put (key "constructor") (.data (.object i) true false true))).bind fun _ =>
  .read fun t =>
  .write {t with extra := {s with functions := (i,fx)::s.functions}} (.done (.object i))

theorem function_effect (s fx h) :
    effect (function s fx) h = some (register h s fx) := by rfl

def respond (s : State) (a : Answer) : Code Answer :=
  .read fun h => .write {h with extra := s} (.done a)

theorem responded (s a h) : effect (respond s a) h = some (quiet h s a).out := by rfl

def reply (s : State) (o : Object) (abrupt : Bool) : Code Answer :=
  (make o).bind fun i =>
  respond s (if abrupt then .throwValue (.object i) else .normal (.object i))

theorem replied (s o abrupt h) :
    effect (reply s o abrupt) h = some (fresh h s o abrupt).out := by rfl

def fields (o : Object) : List (Key × V) → Code Object
  | [] => .done o
  | (k,v)::rest => .read fun _ => fields (o.put k (.fresh v)) rest

theorem fields_effect (o entries h) :
    effect (fields o entries) h =
      some (entries.foldl (fun obj pair => obj.put pair.1 (.fresh pair.2)) o,h) := by
  induction entries generalizing o with
  | nil => rfl
  | cons pair rest ih => cases pair; exact ih _

end JsProof.Test262.ObjectCreate.CreateFlow
