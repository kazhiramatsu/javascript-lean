import Test262TemporalZonePrototypeEnter

/-!
The same saved slot is consulted on both sides of compare. If the
zoned value is the second operand, projection takes place in the world
after allocation of the first date copy. A public read on that exact
heap would still invoke the installed getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalPartialAccess (replace Outside)
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open TemporalText (Fresh Returned)
open Rounding (Civil)
open TemporalPrecision (Pristine Bag Seen)
open TemporalInvalid (MemberLookup Enters New)
open TemporalFast (enabled content)

def getCivil (w : World Unit) (i : ObjectId) : Option Civil :=
  match w.internal i with
  | some (.zonedUTC ns) => Rounding.utc ns
  | _ => none

structure Direct (s : Site) (i : ObjectId) (n : Int) (a : Civil) (w : World Unit) : Prop where
  guarded : Branded s w i n
  internal : getCivil w i = some a

inductive Convert (s : Site) (i : ObjectId) (n : Int) (a : Civil)
    (w : World Unit) : Task → Option Payload → World Unit → Prop where
  | copy : Direct s i n a w → Convert s i n a w .fromValue none w
  | member : s.op ≠ .round → Direct s i n a w → Fresh (realm s) w ⟨.date a.date,.utc⟩ t →
      Convert s i n a w (.member x) (some y) t
  | relative : s.op = .round → Direct s i n a w →
      Convert s i n a w (.member x) (some y) w
  | left : Direct s i n a w → Fresh (realm s) w ⟨.date a.date,.utc⟩ t →
      Fresh (realm s) t ⟨y,.utc⟩ u → Convert s i n a w (.compare true x) (some y) u
  | right : Fresh (realm s) w ⟨y,.utc⟩ t → Direct s i n a t →
      Fresh (realm s) t ⟨.date a.date,.utc⟩ u → Convert s i n a w (.compare false x) (some y) u

variable {s : Site} {op : TemporalInvalid.Op} {w u t z : World Unit} {q : Task}
  {i j : ObjectId} {strict : Bool} {peer : Option Payload} {x : Input}
  {a : Civil} {n : Int} {out : ISO.Result}
variable {base startW : World Unit}

theorem direct (p : Started strict s x n base i startW) (ext : startW.extendsHeap w)
    (pos : Rounding.utc n = some a) : Direct s i n a w := by
  have h := p.later ext
  exact ⟨h,by rw [getCivil,h.slot]; exact pos⟩

theorem convert (p : Started strict s x n base i startW) (ext : startW.extendsHeap w)
    (pos : Rounding.utc n = some a) (valid : (Payload.date a.date).valid = true)
    (entry : Entered strict s t i q peer w) :
    ∃ u, Convert s i n a w q peer u ∧ w.extendsHeap u := by
  have read := direct p ext pos
  obtain ⟨v,fresh,wv⟩ := TemporalText.fresh (realm s) w (v := ⟨.date a.date,.utc⟩) valid
  cases entry with
  | copy => exact ⟨_,.copy read,World.unchanged _⟩
  | member _ _ _ args _ =>
    cases args with
    | direct neq => exact ⟨_,.member neq read fresh,wv⟩
    | relative eq _ => exact ⟨_,.relative eq read,World.unchanged _⟩
  | @compare input j y w first _ made =>
    have good := made.valid.2.2.2
    cases first
    · obtain ⟨b,one,wb⟩ := TemporalText.fresh (realm s) w (v := ⟨y,.utc⟩) good
      obtain ⟨_,two,bu⟩ := TemporalText.fresh (realm s) b (v := ⟨.date a.date,.utc⟩) valid
      exact ⟨_,.right one (direct p (World.append ext wb) pos) two,World.append wb bu⟩
    · obtain ⟨_,two,vu⟩ := TemporalText.fresh (realm s) v (v := ⟨y,.utc⟩) good
      exact ⟨_,.left read fresh two,World.append wv vu⟩

def Invoked (strict : Bool) (op : TemporalInvalid.Op) (i : ObjectId) (n : Int) (a : Civil)
    (q : Task) (w z : World Unit) :=
  let s := target op
  ∃ y result t u, Good op n a q y result ∧ Resolved strict w.heap 0 5 s.target ∧
    Entered strict s w i q y t ∧ Convert s i n a t q y u ∧ Returned (realm s) u result z

theorem invoke (p : Started strict (target op) x n base i startW) (ext : startW.extendsHeap w)
    (pos : Rounding.utc n = some a) (valid : (Payload.date a.date).valid = true)
    (ok : attempt op n a q = true) :
    ∃ z, Invoked strict op i n a q w z ∧ w.extendsHeap z := by
  obtain ⟨y,answer,h⟩ := good ok
  have more := World.append p.made.2.2.2.2.2.2 ext
  have live := p.before.home.live.preserved more
  obtain ⟨t,entry,wt⟩ := enter strict i live ((clean p.before).more more) h.input
  obtain ⟨u,conv,tu⟩ := convert p (World.append ext wt) pos valid entry
  obtain ⟨z,returned,uz⟩ := TemporalText.returned (realm (target op)) u h.valid
  exact ⟨z,⟨y,answer,t,u,h,live.resolved strict,entry,conv,returned⟩,
    World.append wt (World.append tu uz)⟩

end JsProof.Test262.TemporalZonePrototype
