import FlowClassSeries
import Test262ProxyOrigin

/-! Build the target in source order. Edits check extensibility and the
    existing descriptor before changing the object. Revocation and saved
    descriptors remain in the same state as the ordinary target. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyOrigin.OriginFlow
open Objects
open GeneratorMeta (V key)
open Flow.Linear (effect machine sequence fetch insist lookup test)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code World

def initial (p : Plan) : World := {plan := p, target := {}}

def fieldsOf : List (Key × V) → Code Unit
  | [] => .done ()
  | (k,v)::rest =>
    .read fun s => .write {s with target := s.target.put k (.fresh v)} (fieldsOf rest)

theorem initialized (fields s) :
    effect (fieldsOf fields) s =
      some ((),{s with target := fields.foldl (fun o a => o.put a.1 (.fresh a.2)) s.target}) := by
  induction fields generalizing s with
  | nil => rfl
  | cons pair rest ih => cases pair; rw [fieldsOf,effect,effect,ih]; rfl

def build (p : Plan) : Code Unit :=
  match p.target with
  | .callable _ => .done ()
  | .ordinary bare fields =>
    let o : Object := {prototype := if bare then none else some 0}
    .write {plan := p, target := o} (fieldsOf fields)

theorem built (p) :
    effect (build p) (initial p) = some ((),{plan := p, target := p.target.start}) := by
  rw [build]
  cases p.target with
  | callable => rfl
  | ordinary => rw [effect,initialized]; rfl

def editBody : Change → Code Unit
  | .prevent => .read fun s =>
    .write {s with target := {s.target with extensible := false}} (.done ())
  | .define k d => .read fun s =>
    fetch (Properties.validate s.target.extensible (s.target.own k) d) fun bound =>
      .write {s with target := s.target.put k bound} (.done ())

def edit (c : Change) : Code Unit :=
  .read fun s =>
  insist (s.plan.target.plain && s.plan.binding.isSome) (editBody c)

theorem edited (c s) :
    effect (edit c) s = (s.change c).map receipt := by
  rw [edit,effect,World.change]
  cases s.plan.target.plain && s.plan.binding.isSome with
  | false => rfl
  | true =>
    cases c with
    | prevent => rfl
    | define k d =>
      change effect (editBody (.define k d)) s = _
      rw [editBody,effect,editTarget]
      cases Properties.validate s.target.extensible (s.target.own k) d <;> rfl

def prepare (p : Plan) : Code Unit :=
  (build p).bind fun _ => Flow.Series.compile edit p.initial

theorem prepared (p) : effect (prepare p) (initial p) = p.start.map receipt := by
  rw [prepare,sequence,built,Plan.start]
  exact Flow.Linear.Commands.series (run := World.change) (walk := prepareTarget)
    edited (fun _ => rfl) (fun _ _ _ => rfl) _ _

def revoke : Code Unit :=
  .read fun s => insist s.plan.revocable <| .write {s with revoked := true} (.done ())

theorem revoked (s) : effect revoke s = s.revoke.map receipt := by
  rw [revoke,effect,World.revoke]
  cases s.plan.revocable <;> rfl

end JsProof.Test262.ProxyOrigin.OriginFlow
