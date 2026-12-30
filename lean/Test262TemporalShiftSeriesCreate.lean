import Test262TemporalShiftSeriesFields

/-!
Resolve the static method or constructor before the argument and
allocate the result after conversion. Earlier objects stay accessible
even when a factory first constructs a property bag.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
variable {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
variable {b : Base} {arg : Operand} {q : Query} {p : Program} {xs : Bag} {text : Text}
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {m : Host}

theorem inputStep (clean : Clean m.base w) (ok : a.run = some x) :
    ∃ t, InputStep m w a x t ∧ w.extendsHeap t := by
  cases a with
  | direct s => exact ⟨w,.direct (TemporalAccessor.converted ok),World.unchanged _⟩
  | span s =>
    cases h : span s <;> rw [Init.run,h] at ok
    · cases ok
    cases ok
    exact ⟨w,.span (parsed h).1 (parsed h).2,World.unchanged _⟩
  | fields g xs =>
    by_cases eq : g = .duration
    · subst g
      cases h : record xs <;> rw [Init.run,h] at ok
      · cases ok
      cases ok
      have data := contents h
      obtain ⟨j,t,made⟩ := prepare clean data.scan
      exact ⟨_,.duration made data,made.extension⟩
    · have fields : (Init.fields g xs).run =
          TemporalDefault.fields g false xs TemporalDefault.initial := by
        cases g <;> first | rfl | contradiction
      rw [fields] at ok
      have data := TemporalDefault.regulated ok
      obtain ⟨j,t,made⟩ := prepare clean data.scan
      exact ⟨_,.civil eq made data,made.extension⟩

structure Created (strict : Bool) (m : Host) (w : World S) (a : Init)
    (x : Payload) (i : ObjectId) (t : World S) : Prop where
  lookup : Path strict m w a
  callable : Api m a.family w
  arguments : ∃ u, InputStep m w a x u ∧ Make m.base u x i t
  family : x.family = a.family
  held : Stored m.base t i x
  ext : w.extendsHeap t

theorem create (strict : Bool) (ctx : Context m f w) (ok : a.eval f = some x) :
    ∃ i t, Created strict m w a x i t := by
  unfold Init.eval at ok
  obtain ⟨_,choice,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨value,data,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  unfold guard at choice valid
  split at choice <;> try cases choice
  rename_i admitted
  split at valid <;> try cases valid
  rename_i good
  have api := ctx.api _ admitted
  obtain ⟨u,step,ext⟩ := inputStep ctx.clean data
  obtain ⟨i,t,made,held,more⟩ := allocate m.base u good.2
  exact ⟨_,_,api.path strict,api,⟨_,step,made⟩,good.1,held,World.append ext more⟩

end JsProof.Test262.TemporalShiftSeries
