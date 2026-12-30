import Test262TemporalSpanSeriesSource

/-!
Provide one simultaneous heap for the constructor, factory, method,
result prototype and the prototype chains of both option object forms.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalPrecision (Env get Context)
open TemporalShiftSeries (Host Api)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {S : Type} {w v t z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict : Bool} {q : Query}

open GeneratorMeta (key)
open TemporalInvalid.Example (box)
open TemporalShiftSeries (host root owner)

structure Home (m : Host) (fn : ObjectId) (c : Context) (w : World S) : Prop where
  live : Live m.base c.site w
  clean : Pristine m.base fn w
  source : Api m c.family w
  durations : Api m .duration w

theorem Home.keep {c : Context} (h : Home m fn c w) (ext : w.extendsHeap z) :
    Home m fn c z :=
  ⟨h.live.preserved ext,h.clean.more ext,h.source.keep ext,h.durations.keep ext⟩

def world (c : Context) : World Unit :=
  ⟨⟨[root c.family,{}, {},owner 4 11,box c.site.op.name 5,{},box "constructor" 7,{},
    owner 9 12,{},{prototype := some 1},{},{}],()⟩,fun _ => none,0⟩

theorem here (c : Context) : Home (host c.family) 10 c (world c) := by
  obtain ⟨f,back,k⟩ := c
  have ctor : (host f).ctor f = 3 := by cases f <;> rfl
  have fn : (host f).factory f = 11 := by cases f <;> rfl
  have proto : (host f).base.prototype f = 4 := by cases f <;> rfl
  have ne : key "from" ≠ key "prototype" := by decide
  have api : Api (host f) f (world ⟨f,back,k⟩) := by
    constructor
    · rw [ctor]
      exact ⟨root f,rfl,Object.own_put _ _ _⟩
    · rw [ctor,proto]
      exact ⟨owner 4 11,rfl,Object.own_put _ _ _⟩
    · rw [ctor,fn]
      exact ⟨owner 4 11,rfl,(Object.own_put_other _ ne _).trans (Object.own_put _ _ _)⟩
    · rw [ctor,fn]; exact ⟨rfl,rfl⟩
  refine ⟨?_,⟨⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,api,?_⟩
  · refine ⟨⟨root f,rfl,Object.own_put _ _ _⟩,?_,?_,rfl,⟨box _ _,rfl,Object.own_put _ _ _⟩⟩
    · change PrototypeSlot _ 3 ((host f).base.prototype f)
      rw [proto]
      exact ⟨owner 4 11,rfl,Object.own_put _ _ _⟩
    · have same : TemporalInvalid.holder (host f).base (Context.mk f back k).site = 4 := by
        cases back <;> exact proto
      rw [same]
      exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · by_cases eq : f = .duration
    · subst f; exact api
    have diff : key "Duration" ≠ key f.name := by cases f <;> first | decide | contradiction
    have cd : (host f).ctor .duration = 8 := ite_eq_right (Ne.symm eq)
    have fd : (host f).factory .duration = 12 := ite_eq_right (Ne.symm eq)
    have pd : (host f).base.prototype .duration = 9 := ite_eq_right (Ne.symm eq)
    constructor
    · exact ⟨root f,rfl,(Object.own_put_other _ diff _).trans (Object.own_put _ _ _)⟩
    · rw [cd,pd]
      exact ⟨owner 9 12,rfl,Object.own_put _ _ _⟩
    · rw [cd,fd]
      exact ⟨owner 9 12,rfl,(Object.own_put_other _ ne _).trans (Object.own_put _ _ _)⟩
    · rw [cd,fd]; exact ⟨rfl,rfl⟩

end JsProof.Test262.TemporalSpanSeries
