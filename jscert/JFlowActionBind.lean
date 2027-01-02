import JFlowActions

/-!
The second computation sees the updated bindings. Its obligations
apply once the first completed normally, with the actual argument it
returned. Failed computations keep their prefix of committed writes.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

def Record.next (value : Record A) (k : A → Record C) : Record C :=
  match value.result with
  | .error err => ⟨.error err,value.log⟩
  | .ok x =>
    let tail := k x
    ⟨tail.result,value.log ++ tail.log⟩

def Checked.bind (first : Checked m keys rights emit p)
    (k : B → Action D) (tail : ∀ x, Checked m keys rights send (k (emit x))) :
    Checked m keys rights send (Act.bind p k) where
  compute f := (first.compute f).next fun x =>
    (tail x).compute (Journal.applyTo f (first.compute f).log)
  valid := by
    intro f
    rw [Record.next]
    split
    · exact first.valid f
    · exact (first.valid f).append ((tail _).valid _)
  needs cs h f := first.needs cs h f ∧ after (first.compute f).result fun x =>
    (tail x).needs cs h (Journal.applyTo f (first.compute f).log)
  covered := by
    intro cs ok h f
    exact ⟨first.covered ok _ _,after_iff.mpr (fun x _ => (tail x).covered ok _ _)⟩
  runs := by
    intro cs s f gate frame
    have step := first.runs gate.1 frame
    rw [Record.next]
    cases hit : (first.compute f).result with
    | error err =>
      rw [Record.exit,hit] at step
      exact Application.stop step
    | ok x =>
      rw [Record.exit,hit] at step
      have scope := Journal.restored frame (first.valid f)
      have ok := after_iff.mp gate.2 x hit
      have next := (tail x).runs (by rw [Effects.heap]; exact ok) scope
      simp only [Journal.append]
      exact step.thenDo next
  required := by
    intro cs s f out t frame run
    obtain ⟨_,_,left⟩ := Application.prefix_run run
    have ok := first.required frame left
    refine ⟨ok,after_iff.mpr ?_⟩
    intro x hit
    have step := first.runs ok frame
    rw [Record.exit,hit] at step
    have scope := Journal.restored frame (first.valid f)
    have legal := (tail x).required scope ((Application.next_iff step).mp run)
    rw [Effects.heap] at legal
    exact legal

def constant (a : A) : Checked m keys rights emit (Act.pure (emit a)) where
  compute _ := ⟨.ok a,[]⟩
  valid _ := .nil
  needs _ _ _ := True
  covered := fun _ _ _ => trivial
  runs := fun _ _ => .done
  required := fun _ _ => trivial

def simple (p : Action B) (value : Except BinaryScript.Fault A)
    (ok : ∀ {s : World} {sys : Machine},
      Runs sys p s ((Record.mk value []).exit emit) s) : Checked m keys rights emit p where
  compute _ := ⟨value,[]⟩
  valid _ := .nil
  needs _ _ _ := True
  covered := fun _ _ _ => trivial
  runs := fun _ _ => ok
  required := fun _ _ => trivial

theorem Checked.next_iff (first : Checked m keys rights emit p)
    (k : B → Action D) (tail : ∀ x, Checked m keys rights send (k (emit x)))
    (scope : Scope m s keys f rights) :
    (∃ out t, Runs (guarded m cs) (Act.bind p k) s out t) ↔
      first.needs cs s.heap f ∧
        ∀ x, (first.compute f).result = .ok x →
          (tail x).needs cs s.heap (Journal.applyTo f (first.compute f).log) := by
  rw [← after_iff]
  let code := first.bind k tail
  constructor
  · rintro ⟨out,t,run⟩
    exact code.required scope run
  · intro ok
    exact ⟨_,_,code.runs ok scope⟩

end JsProof.JSCert.FlowBridge.Effects
