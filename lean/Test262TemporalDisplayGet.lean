import Test262TemporalDisplayRealm

/-!
All field reads share a receiver. The inherited getter uses the branded
instance, consults its original slot and returns a Number without changing
the heap. Numeric SameValue checks rule out negative zero in the source.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplay
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalRound (Point)
open GeneratorMeta (key V ascii)
open Rounding (Civil)
open Projection (Scalar)
open Objects.Temporal.Epoch (wall Local)

structure Access where
  member : Member
  expected : Int
  deriving Lean.ToExpr

def number (v : View) (k : Member) :=
  Projection.read (.dateTime v.civil.date v.civil.time) k.name

def checkField (x : Source) (v : View) (a : Access) :=
  a.member.admits x && a.member.getter && decide (a.expected.natAbs ≤ 2^53) &&
  decide (number v a.member = some (.integer a.expected))

def native (w : World S) (x : Source) (k : Member) (i : ObjectId) (_ : List V)
    (h : Heap S) : Option (Outcome S V) := do
  let v ← view x
  guard (w.internal i = some v.point.payload)
  let value ← number v k
  return (.normal value.value,h)

def dispatch (ids : Methods) (w : World S) (x : Source) (k : Member) : Calls S :=
  fun fn recv args h =>
    if fn = ids k then
      (enter w.slots (.require x.input.family) recv args h (native w x k)).getD (.typeError,h)
    else (.typeError,h)

structure Loaded (r : Realm) (ids : Methods) (x : Source) (v : View) (w : World S)
    (i : ObjectId) (a : Access) : Prop where
  valid : Resolved x v
  active : r.calls (ids a.member) = true
  value : number v a.member = some (.integer a.expected)
  exact : (Number.ofInt a.expected).finiteUnits =
    some (decide (a.expected < 0),a.expected.natAbs*2^1074)
  get : Get (dispatch ids w x a.member) w.heap i (key a.member.name) (.object i) 2
    (.normal (Scalar.integer a.expected).value,w.heap)

variable {S : Type} {w : World S} {i : ObjectId} {r : Realm} {ids : Methods}
  {a : Access} {v : View} {k : Member} {x : Source}

theorem ready (h : TemporalRound.Held r w v.point i) (cv : Resolved x v) :
    TemporalInvalid.Ready r w x.input.family i := by
  rw [← cv.converted.family]
  exact h.ready

theorem load (av : Available r ids x w) (h : TemporalRound.Held r w v.point i)
    (eq : view x = some v) (ok : checkField x v a = true) : Loaded r ids x v w i a := by
  simp only [checkField,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨allow,access⟩,safe⟩,num⟩ := ok
  have valid := resolved eq
  have rd := ready h valid
  have call : enter w.slots (.require x.input.family) (.object i) [] w.heap (native w x a.member) =
      some (.normal (Scalar.integer a.expected).value,w.heap) := by
    rw [accepted rd.branded,native,eq]
    dsimp only [Bind.bind,Option.bind]
    rw [h.slot,guard,ite_eq_left rfl]
    dsimp only [Bind.bind,Option.bind,Pure.pure]
    rw [num]
  obtain ⟨_,_,_,_,node⟩ := rd
  obtain ⟨_,parent,own⟩ := av.members a.member allow
  rw [Member.slot,access,ite_eq_left rfl] at own
  refine ⟨valid,av.callable _ allow,num,Number.int_exact safe,
    _,Search.parent node rfl rfl (.own parent own),?_⟩
  have same : dispatch ids w x a.member (ids a.member) (.object i) [] w.heap =
      (.normal (Scalar.integer a.expected).value,w.heap) := by
    rw [dispatch,ite_eq_left rfl,call]; rfl
  exact same ▸ Objects.Read.getter

end JsProof.Test262.TemporalDisplay
