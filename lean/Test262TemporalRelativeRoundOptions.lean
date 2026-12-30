import Test262TemporalRelativeRoundRealm

/-!
Model the actual options object for each call. The relativeTo property
refers to a live PlainDate. The other four reads recover the unit and
mode or their missing defaults.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Live Site)
open TemporalRound (Point Held Created Args)
open TemporalDelta (Row)
open TemporalTypes (negateDuration)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open Objects.Temporal.Options (Measure Field Step)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V ascii key guarded unpack)
variable {S : Type} {w t v z : World S} {r : Realm} {i j id l fn g : ObjectId}
  {d e : Duration} {a b : Date} {m : Mode} {unit : Text} {xs : List Literal} {strict : Bool}
open TemporalPrecision (Pristine Bag)
open TemporalInvalid.Example (box)

def bag (m : Mode) (unit : Text) (j : ObjectId) : Bag :=
  .literal [(.roundingMode,.primitive (.text (ascii m.name))),
    (.relativeTo,.object j),(.smallestUnit,.primitive (.text unit))]

def selected (m : Mode) (unit : Text) (s : Step) :=
  s.check .round (settings m unit).lookup = .next

inductive Trace (w : World S) (id : ObjectId) (m : Mode) (unit : Text) (j : ObjectId) :
    List Step → Prop where
  | done : Trace w id m unit j []
  | next {s tail} : TemporalPrecision.Inspect w id (bag m unit j) s →
      selected m unit s → Trace w id m unit j tail → Trace w id m unit j (s::tail)

theorem trace {plan : List Step} (clean : Pristine r fn w)
    (node : w.heap.node id = some ((bag m unit j).object r fn))
    (ok : plan.all (fun step => decide (step.check .round (settings m unit).lookup = .next)) = true) :
    Trace w id m unit j plan := by
  induction plan with
  | nil => exact .done
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine .next ?_ ok.1 (ih ok.2)
    cases s with
    | validate => trivial
    | get k => exact TemporalPrecision.visible clean node k

structure OptionsRead (r : Realm) (fn : ObjectId) (m : Mode) (unit : Text) (a : Date)
    (j : ObjectId) (w : World S) (id : ObjectId) (z : World S) : Prop where
  fresh : w.heap.node id = none
  built : id = w.heap.nodes.length ∧ z = w.push ((bag m unit j).object r fn) none
  order : ∃ plan, Options.readOrder .round .duration = some plan ∧ Trace z id m unit j plan
  relative : (bag m unit j).lookup .relativeTo = .object j ∧ z.internal j = some (.date a)
  absent : (bag m unit j).lookup .largestUnit = .undef ∧
    (bag m unit j).lookup .roundingIncrement = .undef
  text : (bag m unit j).lookup .roundingMode = .primitive (.text (ascii m.name)) ∧
    (bag m unit j).lookup .smallestUnit = .primitive (.text unit)

theorem options (h : Home r fn g w) (held : Held r w (date a) j)
    (ok : (settings m unit).accepts .round .duration = true) :
    ∃ id z, OptionsRead r fn m unit a j w id z ∧ w.extendsHeap z := by
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w ((bag m unit j).object r fn) none
  unfold Args.accepts at ok
  cases order : Options.readOrder .round .duration <;> rw [order] at ok
  · cases ok
  have seen := trace (h.clean.more ext) node ok
  exact ⟨_,_,⟨fresh,⟨rfl,rfl⟩,⟨_,order,seen⟩,⟨rfl,(held.more ext).slot⟩,
    ⟨rfl,rfl⟩,rfl,rfl⟩,ext⟩

end JsProof.Test262.TemporalRelativeRound
