import Test262TemporalAlignedCall

/-!
The loop-invariant start value survives every call. An inline
constructor supplies a new receiver for since and an argument for
until. The direction swaps object identities together with slots.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAligned
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Carry (Params Config)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {strict since : Bool} {p : Params} {xs : List Literal} {start : Source}

structure Block where
  operand : Source
  largest : Text
  smallest : Text
  amount : Option Nat
  expected : List Literal
  deriving Lean.ToExpr, Repr

def Block.params (b : Block) (m : Mode) : Params :=
  ⟨b.largest,b.smallest,Options.ascii m.name,b.amount⟩

def receiver (since : Bool) (a b : α) := if since then b else a
def argument (since : Bool) (a b : α) := if since then a else b

def Block.check (item : Block) (since : Bool) (a : Point) :=
  item.operand.point.any fun b =>
    decide (b.payload.family = a.payload.family) &&
    (Aligned.compute since (item.params .trunc) (receiver since a b).payload
      (argument since a b).payload).any fun d =>
        TemporalHelpers.check (.duration d) .duration item.expected

def Step (strict : Bool) (r : Realm) (fn : ObjectId) (since : Bool) (a : Point)
    (i : ObjectId) (m : Mode) (item : Block) (w z : World S) :=
  ∃ b j t d k, Built item.operand b ∧ Created r w b j t ∧
    Call strict r fn (receiver since a b) (argument since a b)
      (receiver since i j) (argument since i j) since (item.params m) d t k z ∧
    TemporalHelpers.Matches (.duration d) .duration item.expected

theorem ordered (p : Pair r w a b i j) (first : a.payload.valid = true)
    (second : b.payload.valid = true) (since : Bool) :
    Pair r w (receiver since a b) (argument since a b) (receiver since i j) (argument since i j) ∧
      (argument since a b).payload.valid = true ∧ site (receiver since a b) since = site a since := by
  cases since
  · exact ⟨p,second,rfl⟩
  · exact ⟨p.flip,first,(p.sites true).symm⟩

theorem witness {v : Option α} {ok : α → Bool} (h : v.any ok = true) :
    ∃ x, v = some x ∧ ok x = true := by
  cases v with
  | none => cases h
  | some a => exact ⟨a,rfl,h⟩

theorem execute {item : Block} (strict : Bool) (m : Mode) (first : Built start a)
    (held : Held r w a i) (live : Live r (site a since) w) (clean : Pristine r fn w)
    (ok : item.check since a = true) :
    ∃ z, Step strict r fn since a i m item w z ∧ w.extendsHeap z := by
  obtain ⟨b,read,rest⟩ := witness (v := item.operand.point) ok
  obtain ⟨family,good⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨d,done,matchD⟩ := witness good
  have second := built read
  obtain ⟨j,t,made,rhs,wt⟩ := TemporalRound.create r w second.valid
  have pair : Pair r t a b i j :=
    ⟨held.more wt,rhs,(of_decide_eq_true family).symm,first.offset,second.offset⟩
  obtain ⟨order,valid,address⟩ := ordered pair first.valid second.valid since
  have diff := (Aligned.computed done).change (Rounding.readable m).1
  have target : Live r (site (receiver since a b) since) t := by
    rw [address]
    exact live.preserved wt
  obtain ⟨k,z,action,tz⟩ := call strict target (clean.more wt) order valid diff
  exact ⟨z,⟨b,j,t,d,k,second,made,action,TemporalHelpers.matches_check matchD⟩,
    World.append wt tz⟩

end JsProof.Test262.TemporalAligned
