import Test262UnicodeRun
import Test262Unicode

/-!
The header and the entire script body are checked as separate equalities.
The certificate includes an execution in every admissible environment,
including the concrete environment with an empty ordinary global object.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode.Read
open Values Objects Objects.TopLevel

def accepted (cs : List Command) : Bool :=
  !(declared cs).isEmpty && (unique (declared cs) && execute [] cs)

def Outcome (strict : Bool) (env : Env) (cs : List Command) : Prop :=
  ∃ start last, Installed strict env (declared cs) start ∧ Trace strict start cs last

theorem sound {cs : List Command} (ok : accepted cs = true) (strict : Bool)
    {env : Env} (ready : Ready false env (declared cs)) : Outcome strict env cs := by
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  have distinct := nodup h.1
  obtain ⟨start,initialized⟩ := install strict ready.1 distinct ready.2
  have pending : Pending start (declared cs) := by
    intro x mem
    exact ⟨(congrArg (TopLevel.find (.string x)) initialized.locals).trans (ready.2 x mem).1,(initialized.created x mem).1⟩
  obtain ⟨last,run⟩ := simulate strict distinct pending (history := [])
    (by intro x n lookup; cases lookup) h.2
  exact ⟨start,last,initialized,run⟩

structure Derivation (strict : Bool) (effective : String) (cs : List Command) : Prop where
  parsed : ∃ header chars, effective = script strict (header ++ String.ofList chars) ∧
    headerOK header = true ∧ program chars = some cs
  binds : (declared cs).isEmpty = false
  fresh : ∀ env, Ready false env (declared cs) → Outcome strict env cs
  exampleRun : Outcome strict ⟨{},[]⟩ cs

def Pass (strict : Bool) (source : String) : Prop := ∃ cs, Derivation strict source cs

theorem pass {raw header body : String} {chars : Input} {cs : List Command}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (bodyText : body = String.ofList chars) (read : program chars = some cs)
    (ok : accepted cs = true) (strict : Bool) : Pass strict (script strict raw) := by
  have nonempty : (declared cs).isEmpty = false := by
    have h := (Bool.and_eq_true_iff.mp ok).1
    cases e : (declared cs).isEmpty with
    | false => rfl
    | true => rw [e] at h; cases h
  refine ⟨cs,⟨header,chars,?_,comment,read⟩,nonempty,fun _ => sound ok strict,
    sound ok strict (empty_ready false _)⟩
  rw [bind,bodyText]

def candidate (text : String) : Bool :=
  match program text.toList with
  | none => false
  | some cs => accepted cs

end JsProof.Test262.Unicode.Read
