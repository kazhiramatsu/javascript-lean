import Test262TemporalBinaryDurationAccess

/-!
Static operations and zero-argument constructors. Preserve the receiver and the separate inherited toString method across all allocations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {r : Realm} {i j k fn : ObjectId}
  {a : Bag} {d b : Duration} {x y : V} {strict sub : Bool} {s : Text}

inductive Method where
  | fromBag | compare
  | clock (sub : Bool)
  | arithmetic (sub : Bool)
  deriving Repr, Lean.ToExpr

def Method.use : Method → Use
  | .fromBag => .fromString
  | .compare => .compare
  | .clock sub => .arithmetic ⟨.time,[]⟩ sub
  | .arithmetic sub => .arithmetic ⟨.duration,[]⟩ sub

def Method.site (m : Method) : Site := m.use.site

def Method.receiver : Method → Option Point
  | .clock _ => some ⟨.time {},0⟩
  | .arithmetic _ => some (point {})
  | _ => none

def printer (r : Realm) (k : ObjectId) : Realm := {r with fn := k}

def Formatter (r : Realm) (w : World S) :=
  ∃ k, k ≠ r.fn ∧ Live (printer r k) ⟨.duration,.stringify⟩ w

structure Global (r : Realm) (fn : ObjectId) (m : Method) (w : World S) : Prop where
  live : Live r m.site w
  clean : Pristine r fn w
  format : m.site.family = .duration → Formatter r w

def Receiver (r : Realm) (w : World S) (m : Method) (i : ObjectId) :=
  ∀ p, m.receiver = some p → Held r w p i

structure Active (r : Realm) (fn i : ObjectId) (m : Method) (w : World S) : Prop extends
    Global r fn m w where
  held : Receiver r w m i

variable {m : Method}

theorem Global.more (g : Global r fn m w) (ext : w.extendsHeap t) : Global r fn m t := by
  refine ⟨g.live.preserved ext,g.clean.preserved ext,?_⟩
  intro fam
  obtain ⟨k,diff,live⟩ := g.format fam
  exact ⟨k,diff,live.preserved ext⟩

theorem Active.more (h : Active r fn i m w) (ext : w.extendsHeap t) :
    Active r fn i m t :=
  ⟨h.toGlobal.more ext,fun p h' => (h.held p h').more ext⟩

inductive Setup (r : Realm) (w : World S) : Method → ObjectId → World S → Prop where
  | staticCall {m : Method} : m.use.binding = none → m.receiver = none → Setup r w m 0 w
  | fresh {m : Method} {x : Input} {p : Point} {i : ObjectId} {t : World S} :
      m.use.binding = some ⟨"instance",x⟩ → m.receiver = some p →
      TemporalRound.Converted x p → Created r w p i t → Setup r w m i t

theorem setup (g : Global r fn m w) :
    ∃ i t, Setup r w m i t ∧ Active r fn i m t ∧ w.extendsHeap t := by
  have make {p : Point} {x : Input} (bind : m.use.binding = some ⟨"instance",x⟩)
      (eq : m.receiver = some p) (ok : TemporalRound.prepare x = some p) :
      ∃ i t, Setup r w m i t ∧ Active r fn i m t ∧ w.extendsHeap t := by
    have conv := TemporalRound.converted ok
    obtain ⟨i,t,made,held,ext⟩ := TemporalRound.create r w conv.valid (p := p)
    refine ⟨i,t,.fresh bind eq conv made,⟨g.more ext,?_⟩,ext⟩
    intro other h
    rw [Option.some.inj (h.symm.trans eq)]
    exact held
  cases m with
  | fromBag | compare =>
    exact ⟨_,_,.staticCall rfl rfl,⟨g,fun _ h => by cases h⟩,World.unchanged _⟩
  | clock sub => exact make (x := ⟨.time,[]⟩) (p := ⟨.time {},0⟩) rfl rfl rfl
  | arithmetic sub => exact make (x := ⟨.duration,[]⟩) (p := point {}) rfl rfl rfl

end JsProof.Test262.TemporalBinaryDuration
