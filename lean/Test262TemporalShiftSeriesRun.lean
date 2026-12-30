import Test262TemporalShiftSeriesInvoke

/-!
Thread named receivers and actual object identities across the whole
sequence. Realize the proof in a concrete heap as well as in any heap
with the required constructor and method slots.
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
open TemporalDurationString (reserve)
variable {loc : Locations} {name : String} {val : V}

inductive Run (strict : Bool) (m : Host) (f : Family) :
    World S → Env → Locations → List Command → World S → Prop where
  | done {w : World S} {e : Env} {loc : Locations} :
      Locals m w e loc → Run strict m f w e loc [] w
  | bind {w t z : World S} {e : Env} {loc : Locations} {n : String} {a : Init}
      {x : Payload} {i : ObjectId} {cs : List Command} :
      fresh e n = true → Created strict m w a x i t → Bound strict n (.object i) →
      Run strict m f t ((n,some x)::e) (put loc n i) cs z →
      Run strict m f w e loc (.bind n a::cs) z
  | query {w t z : World S} {e next : Env} {loc : Locations} {q : Query} {cs : List Command} :
      reserve e q.result = some next → Invoked strict m f e loc q w t →
      Run strict m f t next loc cs z → Run strict m f w e loc (.assertFields q::cs) z

theorem execute (strict : Bool) (ctx : Context m f w) (locals : Locals m w e loc)
    {cs : List Command} {seen : Bool} (ok : loop f e seen cs = true) :
    ∃ z, Run strict m f w e loc cs z ∧ w.extendsHeap z := by
  induction cs generalizing w e loc seen with
  | nil => exact ⟨_,.done locals,World.unchanged _⟩
  | cons c cs ih =>
    cases c with
    | bind n a =>
      rw [loop,Bool.and_eq_true] at ok
      obtain ⟨new,tail⟩ := ok
      cases hit : a.eval f <;> rw [hit] at tail
      · cases tail
      rw [Option.any_some] at tail
      obtain ⟨i,t,made⟩ := create strict ctx hit
      obtain ⟨z,rest,tz⟩ := ih (ctx.keep made.ext) ((locals.keep made.ext).push n made.held) tail
      exact ⟨_,.bind new made (bound _ _ _) rest,World.append made.ext tz⟩
    | assertFields q =>
      rw [loop,Bool.and_eq_true] at ok
      obtain ⟨pass,tail⟩ := ok
      cases hit : reserve e q.result <;> rw [hit] at tail
      · cases tail
      rw [Option.any_some] at tail
      obtain ⟨t,called,wt⟩ := invoke strict ctx locals pass
      obtain ⟨z,rest,tz⟩ := ih (ctx.keep wt) ((locals.keep wt).used hit) tail
      exact ⟨_,.query hit called rest,World.append wt tz⟩

def Verified (strict : Bool) (p : Program) :=
  enabled p.family = true ∧ Read.family p.steps = some p.family ∧
  ∀ (S : Type) m (w : World S), Context m p.family w →
    ∃ z, Run strict m p.family w [] (fun _ => 0) p.steps z ∧ w.extendsHeap z

theorem verified (strict : Bool) (agree : Read.family p.steps = some p.family)
    (ok : check p = true) : Verified strict p := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,agree,?_⟩
  intro S m w ctx
  exact execute strict ctx (fun _ _ hit => by cases hit) ok.2

theorem realized (h : Verified strict p) :
    ∃ z, Run strict (host p.family) p.family (world p.family) [] (fun _ => 0) p.steps z ∧
      (world p.family).extendsHeap z :=
  h.2.2 _ _ _ (witness _)

end JsProof.Test262.TemporalShiftSeries
