import FlowAsyncPromiseResolveAssign

/-!
Install observers in source order. Their output promise is the one
allocated immediately after the prefix chain. Keep the early queued
then method distinct from a subsequent replacement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseResolveComposition
open AsyncPromiseResolve
open PromiseMethod (World Job Pair Call)
open PromiseMethodComposition (Small)
open PromiseNative (returned changed)
open Flow.Linear (Code effect expansion store fetch insist)


def watch (id : Nat) (o : Watch) : Small Inspection :=
  (PromiseMethodComposition.chain id o.before).bind fun watched => .read fun w =>
    (PromiseMethodComposition.connect watched (.thenPair o.fulfilled o.rejected)).bind fun _ =>
      let seen : Inspection := ⟨watched,w.fresh,o.expectRejection,o.lateWarning⟩
      if o.helper then
        (PromiseMethodComposition.connect w.fresh.dest helperLink).bind fun _ => .done seen
      else .done seen

theorem watch_eq (id : Nat) (o : Watch) (s : World) :
    effect (watch id o) s = register s id o := by
  rw [watch,Flow.Linear.sequence,returned (PromiseMethodComposition.chain_exact ..),register]
  cases PromiseMethod.chain s id o.before with
  | none => rfl
  | some a =>
    obtain ⟨v,w⟩ := a
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect,Flow.Linear.resume,changed (PromiseMethodComposition.connect_exact ..)]
    cases PromiseMethod.connect w v (.thenPair o.fulfilled o.rejected) with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases o.helper with
      | false => rfl
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,Flow.Linear.resume,changed (PromiseMethodComposition.connect_exact ..)]
        rfl

def installHooks (species : Bool) : Small Hooks :=
  if !species then .done {} else .read fun s =>
    match s.read "thenable" with
    | some (.promise id) => insist (s.original id) <| .read fun t =>
      match t.read "value" with
      | some (.object _) => .write {t with nextObject := t.nextObject+1} (.done ⟨some id,none⟩)
      | _ => .blocked "missing species error"
    | _ => .blocked "missing native promise"

theorem install_eq (species : Bool) (s : World) :
    effect (installHooks species) s = prepare s species := by
  cases species with
  | false => rfl
  | true =>
    rw [installHooks,prepare]
    rw [ite_eq_right (by decide),ite_eq_right (by decide),effect]
    cases s.read "thenable" with
    | none => rfl
    | some v =>
      cases v with
      | promise id =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        cases s.original id with
        | false => rfl
        | true =>
          rw [insist,ite_eq_left rfl,effect]
          cases s.read "value" with
          | none => rfl
          | some v => cases v <;> rfl
      | _ => rfl

def update (hooks : Hooks) (yes : Bool) : Small Hooks :=
  if !yes then .done hooks else .read fun s =>
    match s.read "thenable" with
    | some (.promise id) =>
      match s.getThen (.promise id) with
      | .callable (.custom (_ :: _)) =>
        insist (decide (s.read "lateCallCount" = some (PromiseMethod.number 0))) <|
          .write (PromiseMethod.install s (.promise id) (.callable (.custom [])))
            (.done {hooks with late := some id})
      | _ => .blocked "missing custom method"
    | _ => .blocked "missing native promise"

theorem update_eq (h : Hooks) (yes : Bool) (s : World) :
    effect (update h yes) s = replace s h yes := by
  cases yes with
  | false => rfl
  | true =>
    rw [update,replace]
    rw [ite_eq_right (by decide),ite_eq_right (by decide),effect]
    cases s.read "thenable" with
    | none => rfl
    | some v =>
      cases v with
      | promise id =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        cases s.getThen (.promise id) with
        | callable m =>
          cases m with
          | custom xs =>
            cases xs with
            | nil => rfl
            | cons =>
              cases decide (s.read "lateCallCount" = some (PromiseMethod.number 0)) <;> rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl

end JsProof.Test262.AsyncPromiseResolveComposition
