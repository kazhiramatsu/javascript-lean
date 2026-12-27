import Test262DeleteRedirectOrder

/-!
Pair both standard source receipts with an ordering diagnostic. No
unobserved engine implementation choice is part of the statement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteRedirect
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open Objects.Compound.Property (Expression)
open CompoundEnv (referenceError referenceMatch)
open Delete (current thisName)

open Delete (Tokens)

def check : Delete.Program → String → String → Bool
  | ⟨.unbound msg,.reference⟩,body,reported =>
    (bytes body).all (fun c => c.toNat ≤ 127) &&
      decide (GeneratorMeta.ascii body = msg) &&
      decide (reported = mismatch "ReferenceError" "Test262Error")
  | _,_,_ => false

theorem check_shape {p : Delete.Program} {body reported : String}
    (ok : check p body reported = true) :
    p = ⟨.unbound (GeneratorMeta.ascii body),.reference⟩ ∧
    (bytes body).all (fun c => c.toNat ≤ 127) = true ∧
    reported = mismatch "ReferenceError" "Test262Error" := by
  cases p with
  | mk code expected =>
    cases code <;> try cases ok
    cases expected with
    | type => cases ok
    | reference =>
      rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
      cases of_decide_eq_true ok.1.2
      exact ⟨rfl,ok.1.1,of_decide_eq_true ok.2⟩

theorem source_heap {strict : Bool} {msg : Text} {h : World}
    (ok : Delete.Passed strict ⟨.unbound msg,.reference⟩ h) : h = normal := by
  obtain ⟨plan,exit,setup,steps,_⟩ := ok
  have actual : plan.run = some (exit,h) := Deletion.run_iff.mpr steps
  have fixed := (same_as_source setup msg).2.trans (standard_stops msg)
  exact congrArg Prod.snd (Option.some.inj (actual.symm.trans fixed))

def Counterfactual (strict : Bool) (effective body reported : String) : Prop :=
  let msg := GeneratorMeta.ascii body
  let p : Delete.Program := ⟨.unbound msg,.reference⟩
  (bytes body).all (fun c => c.toNat ≤ 127) = true ∧
  (∃ ts, LexedWith Delete.lexAll strict effective ts ∧ Delete.parse ts = some p ∧
    Delete.Passed strict p normal ∧
    ∃ plan, p.code.plan strict = some plan ∧ plan.start = start ∧ plan.run = standard msg) ∧
  Diagnostic msg reported

theorem alternative {src header text : String} {ts : Tokens} {p : Delete.Program}
    {body reported : String}
    (bind : src = header ++ text) (comment : headerOK header = true)
    (lex : Delete.lexAll text = .ok ts) (read : Delete.parse ts = some p)
    (evaluated : p.both = true) (checked : check p body reported = true) (strict : Bool) :
    Counterfactual strict (script strict src) body reported := by
  obtain ⟨eq,ascii,report⟩ := check_shape checked
  cases eq
  cases report
  have ok : (Delete.Program.mk (.unbound (GeneratorMeta.ascii body)) .reference).check strict =
      true := by
    rw [Delete.Program.both,Bool.and_eq_true] at evaluated
    cases strict with
    | false => exact evaluated.1
    | true => exact evaluated.2
  obtain ⟨u,run⟩ := Delete.check_iff.mp ok
  rw [source_heap run] at run
  have keep := run
  obtain ⟨plan,_,lookup,_⟩ := run
  refine ⟨ascii,⟨ts,lexedWith Delete.lexAll bind comment lex strict,read,keep,plan,lookup,same_as_source lookup _⟩,diagnostic _⟩

theorem Counterfactual.standard_pass {strict : Bool} {effective body reported : String}
    (ok : Counterfactual strict effective body reported) : Delete.Pass strict effective := by
  obtain ⟨_,⟨ts,bound,read,ran,_⟩,_⟩ := ok
  exact ⟨ts,_,normal,bound,read,ran⟩
end JsProof.Test262.DeleteRedirect
