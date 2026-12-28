import ObjectTemporalRegionClock
import Test262TemporalZone

/-!
Look up the case-correct identifier in the host projection. Only a
ZonedDateTime stores that identifier. The public name is separate from
its UTC coordinate. No offset lookup is required to cache the name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRegion
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalInvalid (text)
open TemporalZone (Realm Aux Live Action Block Form)
open Region (Clock payload)

abbrev Names := ObjectId → Option Text

def put (ns : Names) (i : ObjectId) (p : Payload) (y : Text) : Names :=
  fun j => if i = j then
    match p with
    | .zonedUTC _ => some y
    | _ => none
  else ns j

theorem frame {i j} (old : i ≠ j) (ns : Names) (p : Payload) (y : Text) :
    put ns i p y j = ns j := by unfold put;rw [ite_eq_right old]

variable {S : Type} {w t : World S} {r : Realm} {k : Now.Kind}
  {x y : Text} {h : Clock} {i : ObjectId}

def run (h : Clock) (r : Realm) (k : Now.Kind) (x : Text) (w : World S) (ns : Names) :
    Option ((Objects.Completion V × World S) × Names) := do
  let a ← Region.key x
  let id ← h.db.lookup a
  let value := payload h id w.heap.nodes.length k
  let (i,t) ← w.create r.proto value
  return ((.normal (.object i),t),put ns i value id)

def Made (h : Clock) (r : Realm) (k : Now.Kind) (x y : Text)
    (w : World S) (i : ObjectId) (t : World S) :=
  let v := payload h y w.heap.nodes.length k
  Region.parse x = some y ∧ w.create r.proto v = some (i,t) ∧ w.Created r.proto v i t ∧
  ∀ ns, run h r k x w ns = some ((.normal (.object i),t),put ns i v y)

theorem make (h : Clock) (r : Realm) (k : Now.Kind) (w : World S)
    (ok : Region.parse x = some y) : ∃ i t, Made h r k x y w i t ∧ w.extendsHeap t := by
  obtain ⟨_,lookup,found,_⟩ := Region.resolved h.db ok
  obtain ⟨i,t,runOK,data⟩ := World.created w r.proto (Region.facts h y w.heap.nodes.length k).2
  refine ⟨_,_,⟨ok,runOK,data,?_⟩,data.2.2.2.2.2.2⟩
  intro ns
  rw [run,lookup]
  dsimp only [Bind.bind,Option.bind]
  rw [found]
  dsimp only
  rw [runOK]
  rfl

end JsProof.Test262.TemporalRegion
