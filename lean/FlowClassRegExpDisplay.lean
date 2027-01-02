import FlowClassStringFlagGetter
import FlowClassConfirm
import Test262RegExpObservation

/-! Resolve source via its own native callback. Flag accessors and
    data properties retain the original receiver. With no user
    callbacks, a normally returning read leaves the heap unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpObservation.FieldFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (V Code OutcomeCode)
open RegExpDisplay (Slots Render Original)
open RegExpSource (fn)
open StringFlags (Realm prototype)
open Flow.OrdinaryAccess (Dispatcher Dispatches get_iff)

def handler (r : Realm) (slots : Slots) (render : Render) : Dispatcher State Empty Empty :=
  fun id recv args =>
    if id = fn then .done (RegExpDisplay.source prototype slots render recv)
    else StringFlags.FlagFlow.handler r.scope id recv args

theorem handles (r slots render) : Dispatches machine
    (handler r slots render) (callbacks r slots render) := by
  intro id recv args h out t
  dsimp only [handler,callbacks,RegExpDisplay.calls]
  by_cases same : id = fn
  · rw [ite_eq_left same,ite_eq_left same]
    exact Flow.Effect.Implements.done _
  rw [ite_eq_right same,ite_eq_right same]
  exact StringFlags.FlagFlow.handles _ _ _ _

def obtainField (r : Realm) (slots : Slots) (render : Render) (i : ObjectId) (f : Field) :
    OutcomeCode V :=
  Flow.OrdinaryAccess.get (handler r slots render) i f.key (.object i) 3

theorem obtain_iff {r slots render i f h out t} :
    Runs machine (obtainField r slots render i f) h out t ↔
      Get (callbacks r slots render) h i f.key (.object i) 3 (out,t) :=
  (get_iff (handles r slots render) i _ _ 3).trans Objects.get_iff.symm

theorem stable {r slots render i f h v t}
    (plain : r.scope.callbacks = [])
    (done : Runs machine (obtainField r slots render i f) h (.normal v) t) : t = h := by
  have quiet {recv d} (read : Objects.Read (callbacks r slots render) h recv d (.normal v,t)) :
      t = h := by
    have hit := Objects.read_iff.mp read
    rcases d with _|(_|⟨_|g,_,_,_⟩) <;> try cases hit <;> try rfl
    change callbacks r slots render g recv [] h = _ at hit
    rw [callbacks,RegExpDisplay.calls] at hit
    by_cases same : g = fn
    · rw [ite_eq_left same] at hit
      exact (congrArg Prod.snd hit).symm
    rw [ite_eq_right same,StringFlags.getter] at hit
    cases flag : StringFlags.builtin g with
    | none => rw [flag,plain] at hit; cases hit
    | some => rw [flag] at hit; exact (congrArg Prod.snd hit).symm
  obtain ⟨_,_,read⟩ := obtain_iff.mp done
  exact quiet read

theorem reading_iff {r slots render i f t x} (plain : r.scope.callbacks = []) :
    Runs machine (obtainField r slots render i f) r.heap (.normal (f.value render x)) t ↔
      Read r i x f slots render ∧ t = r.heap := by
  constructor
  · intro hit
    have same := stable plain hit
    cases same
    exact ⟨obtain_iff.mp hit,rfl⟩
  rintro ⟨seen,rfl⟩
  exact obtain_iff.mpr seen

end JsProof.Test262.RegExpObservation.FieldFlow
