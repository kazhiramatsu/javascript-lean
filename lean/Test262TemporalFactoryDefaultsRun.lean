import Test262TemporalFactoryDefaultsLoop

/-!
Allocate the separate property bag in the final heap of the loop. The theorem covers all compatible initial heaps and has a concrete witness.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryDefaults
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live)
open TemporalTypes (Bag Part Atom Clean)
open TemporalDefault (Expect)
open TemporalOverflow (Item Held Backed factoryOK)
open TemporalInlineOptions (Parents)
open Constrain (Form)
open TemporalHelpers (Helper)
variable {S : Type} {w t u z : World S} {f : Family} {i j k func : ObjectId} {v : Payload}
variable {r : Realm} {strict : Bool} {x : Item} {y : V} {b : Bag}
variable {q : Setup} {a : Row} {rows : List Row} {p : Program}
open TemporalBuiltin (Resolved resolved)
open TemporalReplica (Inspected)

def Executed (strict : Bool) (q : Setup) (p : Program) (w z : World S) :=
  ∃ t u i v, Loop strict q p w t ∧ TemporalTypes.Made q.runtime t p.bag i u ∧
    Sequence strict q p.input.family (.fields p.bag) (.object i) v p.tail u z ∧
    w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (q : Setup) (w : World S),
    Ready q p.input.family w → ∃ z, Executed strict q p w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  intro S q w ctx
  obtain ⟨t,first,wt⟩ := loop strict ctx ok.1.1 ok.1.2
  obtain ⟨i,u,made,stored,tu⟩ := TemporalTypes.made q.runtime t p.bag
  obtain ⟨v,last⟩ := checked ok.2
  have wu := World.append wt tu
  obtain ⟨z,second,uz⟩ := sequence strict (ctx.keep wu) (.record stored) last
  exact ⟨_,_,_,_,_,first,made,second,World.append wu uz⟩

theorem realized (ok : Verified strict p) :
    ∃ q, ∃ w z : World Unit, Ready q p.input.family w ∧ Executed strict q p w z := by
  obtain ⟨q,w,h⟩ := possible p.input.family
  obtain ⟨z,exec⟩ := ok Unit q w h
  exact ⟨q,w,z,h,exec⟩

end JsProof.Test262.TemporalFactoryDefaults
