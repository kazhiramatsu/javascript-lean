import Test262TemporalDisplayPluralBuild

/-!
In every pristine context each measured callback returns two equal primitive strings. A concrete witness for the context prevents an empty universal claim.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayPlural
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open Resolution (singular plural names)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool}
variable {p : Program} {input : Input} {name : String}

def Verified (strict : Bool) (p : Program) :=
  (site p.input.family).target.Listed ∧ 0 < p.units.length ∧
    ∀ (S : Type) r fn (w : World S), Live r (site p.input.family) w → Pristine r fn w →
      ∃ v i a m h t z, Run strict r fn p v i a m w h t z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,listed⟩,positive,small⟩,good⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,positive,?_⟩
  intro S r fn w live clean
  cases hit : p.input.evaluate with
  | none => rw [hit] at good; cases good
  | some v =>
    rw [hit] at good
    obtain ⟨i,h,init⟩ := build strict live hit
    obtain ⟨a,t,literal,ready,ht⟩ := TemporalTypes.literal r h small
    obtain ⟨fresh,node,_,ext⟩ := World.push_state t (dictionary r.objectProto) none
    have kept := World.append ht ext
    have same := World.append init.ext kept
    have method := live.preserved same
    rw [← init.values.2.2.1] at method
    have ctx := Context.mk method (clean.more same) (init.saved.keep kept) (show Holds r _ _ from node)
    obtain ⟨z,visits,last⟩ := loop strict ctx (ready.later ext) good
    exact ⟨v,i,a,_,h,t,z,init,bound _ _ _,literal,bound _ _ _,fresh,rfl,visits,
      ctx.saved.keep last,ready.later (World.append ext last),ctx.dictionary.keep last,
      World.append same last⟩

theorem realized (ok : Verified strict p) :
    ∃ r fn, ∃ w : World Unit, Live r (site p.input.family) w ∧ Pristine r fn w ∧
      ∃ v i a m h t z, Run strict r fn p v i a m w h t z := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness (site p.input.family)
  exact ⟨r,fn,w,live,clean,ok.2.2 _ _ _ _ live clean⟩

end JsProof.Test262.TemporalDisplayPlural
