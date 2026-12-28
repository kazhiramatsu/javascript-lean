import ObjectProxyHas
import ObjectDelete

/-!
ECMA-262 (2025) §10.5.10. Execute an ordinary deletion or trap a
single proxy over an ordinary target. Presence.Hooks supplies a fresh
GetMethod for deleteProperty and an explicit Call. The result is the
internal Boolean before DeletePropertyOrThrow is applied.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Proxies.Removal
open Values

open Presence (keyValue)

variable {S : Type}

def finish (target : ObjectId) (k : Key) (v : Value) (h : Heap S) :
    Option (Outcome S Bool) := do
  if Properties.truthy v then
    let o ← h.node target
    checked (honorsOwn o k none) h true
  else return (.normal false,h)

def choose (hooks : Presence.Hooks S) (target handler : ObjectId) (k : Key) :
    Option ObjectId → Heap S → Option (Outcome S Bool)
  | none,h => Deletion.remove h target k
  | some trap,h =>
    Outcome.after (hooks.call h trap (.object handler) [.object target,keyValue k])
      (finish target k)

def run (hooks : Presence.Hooks S) (h : Heap S) (i : ObjectId) (k : Key) : Option (Outcome S Bool) :=
  match hooks.link h i with
  | .revoked => some (.typeError,h)
  | .ordinary => Deletion.remove h i k
  | .live target handler =>
    if hooks.link h target = .ordinary then
      Outcome.after (hooks.method h handler) (choose hooks target handler k)
    else none

inductive Verified (target : ObjectId) (k : Key) (v : Value) (h : Heap S) :
    Outcome S Bool → Prop where
  | falseResult : Properties.truthy v = false → Verified target k v h (.normal false,h)
  | accepted : Properties.truthy v = true → h.node target = some o → honorsOwn o k none = true →
      Verified target k v h (.normal true,h)
  | rejected : Properties.truthy v = true → h.node target = some o → honorsOwn o k none = false →
      Verified target k v h (.typeError,h)

def Chosen (hooks : Presence.Hooks S) (target handler : ObjectId) (k : Key) :
    Option ObjectId → Heap S → Outcome S Bool → Prop
  | none,h => Deletion.Removed h target k
  | some trap,h =>
    Outcome.Then (hooks.call h trap (.object handler) [.object target,keyValue k])
      (Verified target k)

def Executed (hooks : Presence.Hooks S) (h : Heap S) (i : ObjectId) (k : Key) (out : Outcome S Bool) : Prop :=
  match hooks.link h i with
  | .revoked => out = (.typeError,h)
  | .ordinary => Deletion.Removed h i k out
  | .live target handler =>
      hooks.link h target = .ordinary ∧
      Outcome.Then (hooks.method h handler) (Chosen hooks target handler k) out

variable {hooks : Presence.Hooks S} {h : Heap S} {i target handler : ObjectId} {k : Key}
  {v : Value} {out : Outcome S Bool} {trap : Option ObjectId}

theorem finish_iff : finish target k v h = some out ↔ Verified target k v h out := by
  constructor
  · intro ok
    rw [finish] at ok
    split at ok
    next yes =>
      obtain ⟨o,after,left⟩ := Assign.bind_some_iff.mp ok
      cases test : honorsOwn o k none <;> rw [test] at left <;> cases left
      · exact .rejected yes after test
      · exact .accepted yes after test
    next no => cases ok;exact .falseResult (Bool.eq_false_iff.mpr no)
  · intro rule
    cases rule with
    | falseResult no => rw [finish,no];rfl
    | rejected yes after valid | accepted yes after valid =>
      rw [finish,ite_eq_left yes]
      dsimp only [Bind.bind,Option.bind]
      rw [after]
      dsimp only
      rw [valid];rfl

theorem choose_iff :
    choose hooks target handler k trap h = some out ↔ Chosen hooks target handler k trap h out := by
  cases trap with
  | none => exact Deletion.remove_iff
  | some => exact Outcome.then_iff fun _ _ => finish_iff

theorem run_iff : run hooks h i k = some out ↔ Executed hooks h i k out := by
  unfold run Executed
  cases hooks.link h i with
  | ordinary => exact Deletion.remove_iff
  | revoked => exact ⟨fun hit => (Option.some.inj hit).symm,fun eq => congrArg some eq.symm⟩
  | live target handler =>
    dsimp only
    by_cases ordinary : hooks.link h target = .ordinary
    · rw [ite_eq_left ordinary,and_iff_right ordinary]
      exact Outcome.then_iff fun _ _ => choose_iff
    · rw [ite_eq_right ordinary]
      exact ⟨fun bad => (by cases bad),fun hit => False.elim (ordinary hit.1)⟩

end JsProof.Objects.Proxies.Removal
