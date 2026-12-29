import Test262TypedSliceDetachRealm

/-!
Species constructors take one count. The getter runs before default
construction. A source-detaching custom constructor runs the host operation
before forming the result. The destination-detaching one does the opposite.
The two buffer identities index the post-call byte-length observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Transfer)
open TypedArrays.Species (Arguments Sufficient Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (Memory sourceBuffer outputBuffer resultId initial customId)
open SpeciesConstructor (Selected)

def allocation (a : Task) (e : Element) : Event := .make (a.hook.kind e) a.run.span.count
def args (a : Task) : Arguments := .size a.run.span.count
def issue (a : Task) : Event := .construct a.hook.constructor (args a).values

def body (a : Task) (e : Element) (h : History) : History :=
  let h := emit h (issue a)
  match a.hook with
  | .getter => emit h (allocation a e)
  | .result => detach (emit h (allocation a e)) outputBuffer
  | _ => emit (detach h sourceBuffer) (allocation a e)

def finalHeap (a : Task) (e : Element) := body a e (selected a)

def events (a : Task) (e : Element) : List Event :=
  match a.hook with
  | .getter => [.get 4 (.object 0) [], .detach sourceBuffer, .increment,
      issue a, allocation a e]
  | .result => [issue a, allocation a e, .detach outputBuffer, .increment]
  | _ => [issue a, .detach sourceBuffer, .increment, allocation a e]

theorem ran (a : Task) (e : Element) :
    (finalHeap a e).extra = ⟨a.run.before+1,some a.hook.owner,events a e⟩ := by
  obtain ⟨s,k⟩ := a
  cases k <;> rfl

def readLength (a : Task) (e : Element) (f : Factory) (h : History) (i : ObjectId) : Capacity :=
  if h.extra.off = some i then .detached
  else if i = sourceBuffer then (sample a e f).capacity
  else if i = outputBuffer then (result a e f).capacity
  else .detached

def ops (a : Task) (e : Element) (f : Factory) : TypedArrays.Species.Ops State where
  select := selection
  construct := fun ctor call h =>
    if ctor = a.hook.constructor ∧ call = args a then
      some (.normal (.object resultId),body a e h)
    else none
  slots := fun _ => TypedSpeciesDefault.expose (result a e f)
  load := readLength a e f

theorem called (a : Task) (e : Element) (f : Factory) :
    (ops a e f).construct a.hook.constructor (args a) (selected a) =
      some (.normal (.object resultId),finalHeap a e) := by
  change (if a.hook.constructor = a.hook.constructor ∧ args a = args a then _ else _) = _
  rw [ite_eq_left ⟨rfl,rfl⟩]
  rfl

theorem capacities (a : Task) (e : Element) (f : Factory) :
    (ops a e f).load (entry a) sourceBuffer = (sample a e f).capacity ∧
    (ops a e f).load (finalHeap a e) a.hook.owner = .detached ∧
    (a.hook ≠ .result → (ops a e f).load (finalHeap a e) outputBuffer = (result a e f).capacity) ∧
    (a.hook = .result → (ops a e f).load (finalHeap a e) sourceBuffer = (sample a e f).capacity) := by
  obtain ⟨s,k⟩ := a
  cases k
  · exact ⟨rfl,rfl,fun _ => rfl,fun bad => by cases bad⟩
  · exact ⟨rfl,rfl,fun _ => rfl,fun bad => by cases bad⟩
  · exact ⟨rfl,rfl,fun _ => rfl,fun bad => by cases bad⟩
  · exact ⟨rfl,rfl,fun bad => (bad rfl).elim,fun _ => rfl⟩

theorem returned (a : Task) (e : Element) (f : Factory) :
    (ops a e f).slots (finalHeap a e) resultId = some (result a e f).view := rfl
end JsProof.Test262.TypedSliceDetach
