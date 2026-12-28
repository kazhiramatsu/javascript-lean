import Test262ComputedReservedDefine

/-!
Checked definition steps coincide with the ordinary descriptor rules. A successful assert.throws has a specific failing member and an incompatible requested descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedReserved
open Values (Text Datum Number)
open Objects
open Objects.Properties (Fields)
open ComputedOrder (Frame)

open Classes (Store)
open Properties (Applied define define_iff rejected_iff)

theorem Evaluation.replay {f h ds ans} (ok : Evaluation f h ds ans) :
    run f h ds = some ans := by
  induction ok with
  | done => rfl
  | step alloc node allowed _ ih =>
    rw [run,alloc]
    simp only [node,Option.bind_eq_bind,Option.bind_some,define_iff.mpr allowed,ih]
  | denied alloc node rejected =>
    rw [run,alloc]
    simp only [node,Option.bind_eq_bind,Option.bind_some,rejected_iff.mpr rejected]
    rfl

theorem run_iff {f h ds ans} :
    run f h ds = some ans ↔ Evaluation f h ds ans := by
  refine ⟨?_,Evaluation.replay⟩
  intro ok
  induction ds generalizing h with
  | nil => cases ok; exact .done
  | cons d ds ih =>
    obtain ⟨id,next,alloc⟩ : ∃ id next, d.kind.allocate f h = (id,next) :=
      ⟨_,_,rfl⟩
    rw [run,alloc] at ok
    cases lookup : next.node (d.target f) with
    | none => simp only [lookup,Option.bind_eq_bind,Option.bind_none] at ok; cases ok
    | some o =>
      simp only [lookup,Option.bind_eq_bind,Option.bind_some] at ok
      cases outcome : define o d.name.key (d.kind.fields id) with
      | none =>
        rw [outcome] at ok
        cases ok
        exact .denied alloc lookup (rejected_iff.mp outcome)
      | some updated =>
        rw [outcome] at ok
        exact .step alloc lookup (define_iff.mp outcome) (ih ok)

theorem Evaluation.failure {f h ds next} (ok : Evaluation f h ds (.typeError next)) :
    ∃ (d : Definition) (old : Store) (id : ObjectId) (o : Object), d ∈ ds ∧
      d.kind.allocate f old = (id,next) ∧ next.node (d.target f) = some o ∧
      ¬ ∃ after, Applied o d.name.key (d.kind.fields id) after := by
  induction ds generalizing h with
  | nil => cases ok
  | cons d ds ih =>
    cases ok with
    | step _ _ _ tail =>
      obtain ⟨x,b,id,o,member,fail⟩ := ih tail
      exact ⟨x,b,id,o,.tail _ member,fail⟩
    | denied alloc node fail => exact ⟨d,h,_,_,.head _,alloc,node,fail⟩

def calls (f : Frame) (h : Store) (expected : Nat) : Option Bool := do
  let (.normal (.object other),h) ←
    Classes.WithComputed.applyAccess h f.proto Name.ctor.key .get | none
  guard (other ≠ f.ctor)
  let (receiver,h) ← f.receiver h
  let (.normal (.primitive (.number actual)),_) ←
    Classes.WithComputed.applyAccess h receiver Name.ctor.key .invoke | none
  pure (decide (actual = Number.ofNat expected))

def accepted : Test → Frame → Completion → Bool
  | .throws, _, .typeError _ => true
  | .declaration, _, .normal _ => true
  | .called n, f, .normal h => calls f h n == some true
  | _,_,_ => false

def completion (strict : Bool) (test : Test) : Datum :=
  match test with
  | .declaration => if strict then .text ((bytes "use strict").map Char.toNat) else .undef
  | _ => .undef

end JsProof.Test262.ComputedReserved
