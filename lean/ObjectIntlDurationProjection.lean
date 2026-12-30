import ObjectIntlDurationTable
import Test262Reflexivity

/-!
Successful resolution visits the complete table, so the two possible
key lists require no assumptions about the locale payloads, precision
or unit styles. The fractionalDigits option is read even when absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Styles
open Values (Text)
open ResultTable (Good)
open Enumerate (spelling)
variable {o : Object} {two : Bool} {base : Form} {prev : Option Form} {ks : List Axis}

def unitNames (ks : List Axis) :=
  ks.flatMap (fun k => [k.name,displayName k]) ++ ["fractionalDigits"]

private theorem unitKeys {k names r}
    (hit : resolveUnit o two base prev k = some ⟨names,.ok r⟩) :
    names = [k.name,displayName k] := by
  rw [resolveUnit] at hit
  obtain ⟨a,_,hit⟩ := Assign.bind_some_iff.mp hit
  cases a with
  | error _ => cases hit
  | ok style =>
    obtain ⟨v,_,finish⟩ := Assign.bind_some_iff.mp hit
    cases v with
    | error _ => cases finish
    | ok display =>
      dsimp only at finish
      cases choice : get two base prev k style display with
      | none => rw [choice] at finish; cases finish
      | some row => rw [choice] at finish; cases finish; rfl

private theorem complete {a : Answer} (steps : Run o two base prev ks a) :
    ∀ s, a.result = .ok s → s.pairs.map Prod.fst = ks ∧ a.reads = unitNames ks := by
  induction steps with
  | done hit =>
    rw [last] at hit
    obtain ⟨v,_,tail⟩ := Assign.bind_some_iff.mp hit
    cases tail
    cases v <;> intro s eq <;> cases eq
    exact ⟨rfl,rfl⟩
  | invalid _ => intro s eq;cases eq
  | @unit prior k rest names r a hit _ ih =>
    intro s eq
    rw [unitKeys hit] at *
    obtain ⟨reads,answer⟩ := a
    cases answer with
    | error _ => cases eq
    | ok t =>
      cases eq
      obtain ⟨all,order⟩ := ih t rfl
      change reads = _ at order
      refine ⟨congrArg (List.cons k) all,?_⟩
      rw [Answer.prepend]
      dsimp only
      rw [order]
      rfl

theorem full {a : Answer} (steps : Chosen o two a) {s : Slots} (eq : a.result = .ok s) :
    s.pairs.map Prod.fst = ordered ∧ a.reads = Options.names .duration := by
  cases steps with
  | reject => cases eq
  | selected _ _ proof =>
    obtain ⟨axes,names⟩ := complete proof s eq
    refine ⟨axes,?_⟩
    rw [Answer.prefixing]
    dsimp only
    rw [names]
    rfl

theorem validLabels (d : Bool) : Good (labels ordered d) := by
  apply ResultTable.admitted
  cases d <;> kernel_rfl

theorem eligible {a : Answer} (steps : Chosen o two a) {s : Slots} (eq : a.result = .ok s) :
    Good s.names := by
  rw [Slots.names,(full steps eq).1]
  exact validLabels _

end JsProof.Objects.Intl.Duration.Styles
