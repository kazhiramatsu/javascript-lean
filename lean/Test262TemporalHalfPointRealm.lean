import Test262TemporalHalfPointTrial

/-!
Both difference functions are simultaneously visible, as is the total
function on Duration.prototype. A concrete heap witnesses consistency.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
variable {S : Type} {w t v z : World S} {i j k l fn g : ObjectId} {r : Realm}
  {a b : Point} {q : Nat} {u : Measure} {d : Duration} {strict since : Bool}
open TemporalShiftSeries (Host Api)
variable {h : Host} {f : Family} {x : Trial} {ref : Reference}

open TemporalInvalid.Example (box)
open TemporalShiftSeries (owner root)

def site (f : Family) (since : Bool) : Site :=
  ⟨f,if since then .since else .until⟩

def totalSite : Site := ⟨.duration,.total⟩

def durationRealm (h : Host) (g : ObjectId) : Realm :=
  {h.base with ctor := h.ctor .duration, fn := g}

structure Home (h : Host) (f : Family) (fn g : ObjectId) (w : World S) : Prop where
  source : Api h f w
  clean : Pristine h.base fn w
  method : ∀ since, Live (h.atOp since) (site f since) w
  total : Live (durationRealm h g) totalSite w

theorem Home.keep (home : Home h f fn g w) (wt : w.extendsHeap t) : Home h f fn g t :=
  ⟨home.source.keep wt,home.clean.more wt,fun back => (home.method back).preserved wt,
    home.total.preserved wt⟩

def host (f : Family) : Host :=
  let base := TemporalShiftSeries.host f
  {base with base := {base.base with calls := fun i => base.base.calls i || i == 13}}

def methods := (box "until" 5).put (key "since") (.data (.object 10) true false true)

def world (f : Family) : World Unit :=
  ⟨⟨[root f,{}, {},owner 4 11,methods,{},box "constructor" 7,{},owner 9 12,
    box "total" 13,{},{},{},{},{prototype := some 1}],()⟩,fun _ => none,0⟩

theorem here (f : Family) (good : f ≠ .duration) : Home (host f) f 14 13 (world f) := by
  have ctor : (host f).ctor f = 3 := by cases f <;> rfl
  have factory : (host f).factory f = 11 := by cases f <;> rfl
  have proto : (host f).base.prototype f = 4 := by cases f <;> rfl
  have ne : key "from" ≠ key "prototype" := by decide
  have ct : (host f).ctor .duration = 8 := ite_eq_right (Ne.symm good)
  have dp : (host f).base.prototype .duration = 9 := ite_eq_right (Ne.symm good)
  have diff : key "Duration" ≠ key f.name := by cases f <;> first | decide | contradiction
  refine ⟨?_,⟨⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,?_,?_⟩
  · constructor
    · rw [ctor]
      exact ⟨root f,rfl,Object.own_put _ _ _⟩
    · rw [ctor,proto]
      exact ⟨owner 4 11,rfl,Object.own_put _ _ _⟩
    · rw [ctor,factory]
      exact ⟨owner 4 11,rfl,(Object.own_put_other _ ne _).trans (Object.own_put _ _ _)⟩
    · rw [ctor,factory]; exact ⟨rfl,rfl⟩
  · intro back
    refine ⟨⟨root f,rfl,Object.own_put _ _ _⟩,?_,?_,?_,⟨box _ _,rfl,Object.own_put _ _ _⟩⟩
    · change PrototypeSlot _ 3 ((host f).base.prototype f)
      rw [proto]
      exact ⟨owner 4 11,rfl,Object.own_put _ _ _⟩
    · have eq : TemporalInvalid.holder ((host f).atOp back) (site f back) = 4 := by
        cases back <;> exact proto
      rw [eq]
      cases back
      · have distinct : key "until" ≠ key "since" := by decide
        exact ⟨methods,rfl,(Object.own_put_other _ distinct _).trans (Object.own_put _ _ _)⟩
      · exact ⟨methods,rfl,Object.own_put _ _ _⟩
    · cases back <;> rfl
  · refine ⟨⟨root f,rfl,(Object.own_put_other _ diff _).trans (Object.own_put _ _ _)⟩,
      ?_,?_,rfl,⟨box _ _,rfl,Object.own_put _ _ _⟩⟩
    · change PrototypeSlot _ ((host f).ctor .duration) ((host f).base.prototype .duration)
      rw [ct,dp]
      exact ⟨owner 9 12,rfl,Object.own_put _ _ _⟩
    · have eq : TemporalInvalid.holder (durationRealm (host f) 13) totalSite = 9 := dp
      rw [eq]
      exact ⟨box "total" 13,rfl,Object.own_put _ _ _⟩

end JsProof.Test262.TemporalHalfPoint
