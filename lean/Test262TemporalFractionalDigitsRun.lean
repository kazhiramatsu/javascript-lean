import Test262TemporalFractionalDigitsState

/-!
Receiver addresses are fixed by lexical declarations and persist
through every assertion. Both the ordinary and exceptional paths
thread the resulting heap into the next statement.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFractionalDigits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step Decision)
open Objects.Temporal.FractionalDigits (Layout Floor numeric Fixed matchesFixed)
open TemporalInvalid (Realm Site Live Caught)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Saved site)
open TemporalLex (Reader take word string endTest)

inductive Runs (strict : Bool) (r : Realm) (fn : ObjectId) (f : Family) :
    World S → Address → Names → Option Text → List Line → World S → Prop where
  | nil {w a ns z} : Known a strict r f w ns → Runs strict r fn f w a ns z [] w
  | make {w t u : World S} {a name ns z v i rest} {input : Input} :
      lookup name ns = none → input.family = f →
      Created strict r w name input v i u →
      Runs strict r fn f u (addName a name i) ((name,v)::ns) z rest t →
      Runs strict r fn f w a ns z (.make name input :: rest) t
  | call {w b u t : World S} {a : Address} {name ns z j next rest} {v : Payload} {q : Query} :
      lookup name ns = some v → v.family = f →
      TemporalBuiltin.Bound strict name (a name) →
      Observed r fn w v (a name) q j b u →
      Stored strict z q.use q.expected next →
      Runs strict r fn f u a ns next rest t →
      Runs strict r fn f w a ns z (.call name q :: rest) t

variable {S : Type} {r : Realm} {w : World S} {fn : ObjectId} {f : Family}
  {strict : Bool} {a : Address} {ns : Names} {z : Option Text}

theorem runs {lines} (live : Live r (site f) w) (clean : Pristine r fn w)
    (known : Known a strict r f w ns) (ok : walk f ns z lines = true) :
    ∃ t, Runs strict r fn f w a ns z lines t ∧ w.extendsHeap t := by
  induction lines generalizing w a ns z with
  | nil => exact ⟨_,.nil known,World.unchanged _⟩
  | cons line lines ih =>
    cases line with
    | make name input =>
      rw [walk] at ok
      obtain ⟨both,ok⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨family,absent⟩ := Bool.and_eq_true_iff.mp both
      have family := of_decide_eq_true family
      have none : lookup name ns = none := by
        cases eq : lookup name ns with
        | none => rfl
        | some x => rw [eq] at absent; cases absent
      cases hit : input.evaluate with
      | none => rw [hit] at ok; cases ok
      | some v =>
        rw [hit] at ok
        obtain ⟨i,u,step,ext⟩ := create strict name (by rw [family]; exact live) hit
        have added := (known.keep ext).add (step.source.2.2.1.trans family) step.initialized step.saved
        obtain ⟨t,tail,more⟩ := ih (live.preserved ext) (clean.more ext) added ok
        exact ⟨_,.make none family step tail,World.append ext more⟩
    | call name q =>
      rw [walk] at ok
      cases hit : lookup name ns with
      | none => rw [hit] at ok; cases ok
      | some v =>
        rw [hit] at ok
        obtain ⟨test,ok⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨family,bound,saved⟩ := known name v hit
        obtain ⟨j,b,u,obs,ext⟩ := invoke (by rw [family]; exact live) clean saved (q := q) test
        cases eq : store z q with
        | none => rw [eq] at ok; cases ok
        | some next =>
          rw [eq] at ok
          obtain ⟨t,tail,more⟩ := ih (live.preserved ext) (clean.more ext) (known.keep ext) (z := next) ok
          exact ⟨_,.call hit family bound obs (stored eq strict) tail,World.append ext more⟩

def initial : Address := fun _ => 0

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r fn} {w : World S}, Live r (site p.family) w → Pristine r fn w →
    ∃ t, Runs strict r fn p.family w initial [] none p.steps t ∧ w.extendsHeap t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r fn w live clean
  exact runs live clean (by intro name v hit; cases hit) ok

theorem realized {p : Program} (pass : Verified strict p) :
    ∃ r fn, ∃ w : World Unit, Live r (site p.family) w ∧ Pristine r fn w ∧
      ∃ t, Runs strict r fn p.family w initial [] none p.steps t ∧ w.extendsHeap t := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness (site p.family)
  exact ⟨r,fn,w,live,clean,pass live clean⟩

end JsProof.Test262.TemporalFractionalDigits
