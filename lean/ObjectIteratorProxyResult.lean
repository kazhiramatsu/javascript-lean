import ObjectIteratorEagerLaws
import ObjectProxyDispatch

/-! Parameterize only the result object in IteratorStepValue. The
already captured next method still executes on the original iterator.
A proxy get can terminate before any consumer callback or close. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.ProxyResult
open Assignment.Closing (Hooks)
open Keyed.Constructor (doneKey valueKey)
variable {S : Type}

def read (ops : Hooks S) (px : Proxies.Hooks S) (k : Key) (h : Heap S)
    (i : ObjectId) : Reply S Value :=
  reply h (Proxies.get px ops.call h i k (.object i))

def complete (ops : Hooks S) (px : Proxies.Hooks S) (h : Heap S) (i : ObjectId) : Reply S Bool :=
  match read ops px doneKey h i with
  | (.error e,t) => (.error e,t)
  | (.ok v,t) => (.ok (Properties.truthy v),t)

def protocol (ops : Hooks S) (px : Proxies.Hooks S) (r : Record) :=
  {operations ops true r.iterator 0 with
    done := complete ops px
    value := read ops px valueKey}

def transfer (ops : Hooks S) (px : Proxies.Hooks S) (r : Record)
    (h : Heap S) (c : Eager.Cursor) : Option (Eager.Transfer S) :=
  (observed (Spread.stepValue (protocol ops px r) r h)).bind (Eager.after ops r c)

def Failed (ops : Hooks S) (px : Proxies.Hooks S) (r : Record) (h : Heap S)
    (e : Value) (t : Heap S) :=
  ∃ i s v u, advance ops h r.iterator r.method = (.ok i,s) ∧
    Proxies.get px ops.call s i doneKey (.object i) = some (.normal v,u) ∧
    Properties.truthy v = false ∧
    Proxies.get px ops.call u i valueKey (.object i) = some (.throwValue e,t)

theorem completed {ops : Hooks S} {px h i u}
    (ok : complete ops px h i = (.ok false,u)) :
    ∃ v, Proxies.get px ops.call h i doneKey (.object i) = some (.normal v,u) ∧
      Properties.truthy v = false := by
  unfold complete read at ok
  cases get : Proxies.get px ops.call h i doneKey (.object i) with
  | none => rw [get] at ok; cases ok
  | some p =>
    obtain ⟨tag,t⟩ := p
    rw [get] at ok
    cases tag with
    | normal v =>
      change (Except.ok (Properties.truthy v),t) = (Except.ok false,u) at ok
      injection ok with value state
      cases state
      exact ⟨v,rfl,Except.ok.inj value⟩
    | _ => cases ok

theorem thrown {ops : Hooks S} {px h i u e}
    (ok : read ops px valueKey h i = (.error (some (.thrown e)),u)) :
    Proxies.get px ops.call h i valueKey (.object i) = some (.throwValue e,u) := by
  unfold read at ok
  cases get : Proxies.get px ops.call h i valueKey (.object i) with
  | none => rw [get] at ok; cases ok
  | some p =>
    obtain ⟨tag,t⟩ := p
    rw [get] at ok
    cases tag <;> cases ok
    rfl

theorem failed_iff {ops : Hooks S} {px r h e t} :
    Spread.stepValue (protocol ops px r) r h = .stop (.abrupt .value (some (.thrown e))) t ↔
      Failed ops px r h e t := by
  constructor
  · intro step
    unfold Spread.stepValue at step
    dsimp only [protocol,operations] at step
    split at step
    · cases step
    next i s got =>
      split at step
      · cases step
      · cases step
      next u check =>
        split at step
        next reason z pick =>
          cases step
          obtain ⟨v,hit,truth⟩ := completed check
          exact ⟨i,s,v,u,got,hit,truth,thrown pick⟩
        · cases step
  · rintro ⟨i,s,v,u,got,hit,truth,pick⟩
    unfold Spread.stepValue
    dsimp only [protocol,operations]
    rw [got]
    have check : complete ops px s i = (.ok false,u) := by
      rw [complete,read,hit]
      change (Except.ok (Properties.truthy v),u) = _
      rw [truth]
    have final : read ops px valueKey u i = (.error (some (.thrown e)),t) := by
      rw [read,pick]; rfl
    simp only [check,final]

theorem propagates {ops : Hooks S} {px r h e t} (failed : Failed ops px r h e t)
    (c : Eager.Cursor) :
    transfer ops px r h c = some (.stop (.throwValue e),t) := by
  rw [transfer,failed_iff.mpr failed]
  rfl

end JsProof.Objects.Iteration.ProxyResult
