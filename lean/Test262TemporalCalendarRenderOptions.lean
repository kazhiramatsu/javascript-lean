import Test262TemporalCalendarRenderCreate

/-!
Resolve display options in the instance's ordered read plan. For JSON
the argument is ignored, even with an observable option getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalJsonRender (Live Method)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (settings Resolved Saved Bound)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarRender (Name Show Intl display option)
open TemporalTypes (Available)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {h : CalendarId.Host}
  {i j fn : ObjectId} {x y : Row} {p : Program} {v : Payload} {s : Show} {q : Plan}
  {l : List Literal} {n : Name} {b : Bag} {a : ObjectId} {c : Slots}

def ReadsPlan (w : World S) (j : ObjectId) (f : Family) (b : Bag) (s : Show) :=
  ∃ order cfg, Options.readOrder .display f = some order ∧
    Resolved w j f b cfg ∧
    option (TemporalStringPrecision.text (TemporalStringPrecision.read b order .calendarName)) = some s

theorem options (seen : ∀ k, TemporalPrecision.Seen w j b k)
    (ok : choose f b = some s) : ReadsPlan w j f b s := by
  unfold choose at ok
  cases order : Options.readOrder .display f with
  | none => rw [order] at ok; cases ok
  | some steps =>
    rw [order] at ok
    dsimp only [Option.bind] at ok
    cases found : settings f b with
    | none => rw [found] at ok; cases ok
    | some cfg =>
      rw [found] at ok
      exact ⟨steps,cfg,order,TemporalStringPrecision.resolved seen found,ok⟩

def passed (j : ObjectId) : Bag → List V
  | .absent => []
  | .missing => [.undef]
  | _ => [.object j]

def Supply (r : Realm) (fn : ObjectId) (f : Family) (b : Bag)
    (w : World S) (s : Show) (j : ObjectId) (t : World S) :=
  w.heap.node j = none ∧ j = w.heap.nodes.length ∧
  t = w.push (b.object r fn) none ∧ ReadsPlan t j f b s

theorem supply (clean : Pristine r fn w) (ok : choose f b = some s) :
    ∃ j t, Supply r fn f b w s j t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w (b.object r fn) none
  exact ⟨_,_,⟨fresh,rfl,rfl,options (TemporalPrecision.visible (clean.more ext) node) ok⟩,ext⟩

def invoke (q : Plan) (f : Family) (c : Slots) (w : World S) (i : ObjectId) (args : List V) :=
  enter w.slots (.require f) (.object i) args w.heap fun id _ heap => do
    let payload ← w.internal id
    let name ← c id
    let style ← q.mode f
    let str ← display name style payload
    return (.normal (text str),heap)

theorem reads_slot (saved : Saved r w v i) (tag : c i = some n) (mode : q.mode v.family = some s)
    {out : Text} (correct : display n s v = some out) (args : List V) :
    invoke q v.family c w i args = some (.normal (text out),w.heap) := by
  rw [invoke,accepted saved.ready.branded]
  rw [saved.content,tag,mode]
  change (display n s v).bind _ = _
  rw [correct]
  rfl

theorem no_get (c : Slots) (w : World S) (i : ObjectId) (f : Family) (args : List V) :
    invoke .ignored f c w i args = invoke .json f c w i [] := by
  unfold invoke enter
  rfl

end JsProof.Test262.TemporalCalendarRender
