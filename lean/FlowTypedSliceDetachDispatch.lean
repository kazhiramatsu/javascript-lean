import FlowTypedWindowRefresh
import FlowTypedWindowLookup
import Test262TypedSliceDetach

/-! The getter and construction hooks emit the actual event sequence,
including the owner of the detached buffer. Incrementing the counter
follows detachment and precedes the hook's continuation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetachComposition
open TypedSliceDetach
open TypedSpecies (initial resultId sourceBuffer outputBuffer)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Span Transfer)
open Objects.TypedArrays.Species (Arguments)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {a b : Task} {e : Element} {f : Factory} {h t : History}
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open Flow.TypedSpecies (Builder ImplementsBuilder)
open Flow.Linear (sequence require)
open Flow.Effect (Implements)

def record (x : Event) : Code History Unit := .read fun h => .write (emit h x) (.done ())

def release (id : Nat) : Code History Unit :=
  (record (.detach id)).bind fun _ =>
    .read fun h => .write {h with extra:={h.extra with off:=some id}} <|
      (record .increment).bind fun _ =>
        .read fun s => .write {s with extra:={s.extra with counter:=s.extra.counter+1}} (.done ())

theorem release_effect (i : Nat) (h : History) :
    effect (release i) h = some ((),detach h i) := rfl

def fire : Dispatcher TypedSliceDetach.State Empty Empty := fun id self args =>
  if id = 4 ∧ self = .object 0 ∧ args = [] then
    (record (.get id self args)).bind fun _ =>
      (release sourceBuffer).bind fun _ => .done (.normal .undef)
  else .done .typeError

theorem dispatches : Dispatches machine fire TypedSliceDetach.read := by
  intro fn self args s out u
  rw [Flow.Linear.runs_iff]
  unfold fire TypedSliceDetach.read
  dsimp only
  by_cases hit : fn = 4 ∧ self = .object 0 ∧ args = []
  · rw [ite_eq_left hit,ite_eq_left hit]
    rfl
  · rw [ite_eq_right hit,ite_eq_right hit]
    rfl

def produce (a : Task) (e : Element) : Code History Unit :=
  (record (issue a)).bind fun _ =>
    match a.hook with
    | .getter => record (allocation a e)
    | .result => (record (allocation a e)).bind fun _ => release outputBuffer
    | _ => (release sourceBuffer).bind fun _ => record (allocation a e)

theorem produce_effect (a : Task) (e : Element) (h : History) :
    effect (produce a e) h = some ((),body a e h) := by
  rcases a with ⟨s,k⟩
  cases k <;> rfl

def build (a : Task) (e : Element) : Builder TypedSliceDetach.State Empty Empty :=
  fun ctor supplied =>
  require (ctor = a.hook.constructor ∧ supplied = args a) <|
    (produce a e).bind fun _ => .done (.normal (.object resultId))

theorem builder (a : Task) (e : Element) (f : Factory) :
    ImplementsBuilder machine (ops a e f) (build a e) := by
  intro ctor supplied h out t
  rw [build,Flow.Linear.require_iff,Flow.Linear.runs_iff]
  dsimp only [ops]
  rw [sequence,produce_effect]
  by_cases ok : ctor = a.hook.constructor ∧ supplied = args a
  · rw [ite_eq_left ok]
    exact ⟨And.right,fun hit => ⟨ok,hit⟩⟩
  · rw [ite_eq_right ok]
    exact ⟨fun no => False.elim (ok no.1),fun no => (nomatch no)⟩

end JsProof.Test262.TypedSliceDetachComposition
