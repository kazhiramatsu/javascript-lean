import Test262TemporalMonthCapWorld

/-!
The maximum day and its constrained successor give distinct
objects with equal internal reference dates. Check both identities
again after constructing and catching the RangeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (LiteralObject OptionsObject CaughtTrace literal option allocateError)
open TemporalMonthReference (Instance host)
open TemporalLunarDelta (Preserves exposed factory)

variable {s : Civil.System} {xs : List Period} {k : Kind} {a : Entry} {q : Query}
variable {S : Type} {r : Realm} {w u t : World S} {i j n : Nat}

structure Body (strict : Bool) (r : Realm) (s : Civil.System) (xs : List Period)
    (k : Kind) (a : Entry) (w t : World S) : Prop where
  accepts : k.admits a
  mode : k.mode ≠ .reject
  trace : ∃ u z b v i j, Early strict r s xs a w k.before u ∧
    Boundary s xs a.code (k.days a) (firstYear a) v ∧
    From strict r u (args s a (point (k.days a))) .implicit v i z ∧
    From strict r z (args s a (point (k.days a+1))) k.mode v j b ∧
    i ≠ j ∧ Instance r b i v ∧ Instance r b j v ∧
    (k.equality → b.internal i = b.internal j) ∧
    CaughtTrace strict r b (args s a (point (k.days a+1))) .reject t ∧
    Instance r t i v ∧ Instance r t j v

theorem body (strict : Bool) (live : Live r site w) (full : Complete s xs)
    (ok : checkRow s xs k a) :
    ∃ t, Body strict r s xs k a w t ∧ w.extendsHeap t := by
  have h := derived full ok
  obtain ⟨v,limit⟩ := h.limit
  have valid := limit.accepted.chosen.stored
  obtain ⟨u,start,e⟩ := early strict live full h.start
  obtain ⟨i,z,ok1,f⟩ := make strict (live.preserved e) .implicit h.normal valid
  have first := World.append e f
  obtain ⟨j,b,ok2,g⟩ := make strict (live.preserved first) k.mode h.over valid
  have both := World.append first g
  obtain ⟨t,caught,kept⟩ := allocateError strict (live.preserved both) .reject h.over
  obtain ⟨_,_,_,_,_,_,one⟩ := ok1.2
  obtain ⟨_,_,_,_,_,_,two⟩ := ok2.2
  have still := saved one g
  refine ⟨t,⟨h.accepts,?_,u,z,b,v,i,j,start,limit,ok1,ok2,distinct one ok2,still,two,
    fun _ => still.2.1.trans two.2.1.symm,caught,saved still kept,saved two kept⟩,World.append both kept⟩
  cases k with
  | leap flag => cases flag <;> decide
  | _ => exact fun h => by cases h

end JsProof.Test262.TemporalMonthCap
