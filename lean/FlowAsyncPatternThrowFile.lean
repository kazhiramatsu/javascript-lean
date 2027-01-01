import FlowAsyncPatternThrowRun

/-! The checked script and the staged generator-call trace share
    both the thrown completion and the final observable store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPatternThrowComposition
open AsyncPatternThrow
open BindingComposition (Reply Task machine expansion Code atomic atomStep chain next value Exact
  sequence_exact setup_exact binding_exact test_exact)
open Destructuring (entryState test global)
open Flow (Runs)

variable {p : AsyncPatternThrow.Program} {s t u : Store} {v : Val}

def Success (p : AsyncPatternThrow.Program) : Prop :=
  ∃ halted last, Evaluates p halted last

theorem success_iff : Success p ↔ p.Passes := by
  constructor
  · rintro ⟨s,_,run⟩
    exact ⟨s,(execution_iff.mp run).1⟩
  · rintro ⟨s,run⟩
    exact ⟨s,_,execution_iff.mpr ⟨run,rfl⟩⟩

theorem check_iff (p : AsyncPatternThrow.Program) : p.check = true ↔ Success p :=
  p.check_iff.trans success_iff.symm

theorem rejected (h : p.check = false) : ¬ Success p :=
  fun ok => Bool.false_ne_true (h.symm.trans ((check_iff p).mpr ok))

theorem early_failure {e : Runtime.Error}
    (bad : (prepare p).run (entryState p.call) = some (.error e,t)) : ¬ Success p :=
  rejected (AsyncPatternThrow.Program.without_throw (prep_failure bad))

theorem normal_creation (pre : Prepared p v s)
    (bound : (Destructuring.bindValue p.pattern v).run s = some (.ok (),t)) : ¬ Success p :=
  rejected (AsyncPatternThrow.Program.created pre bound)

theorem missing_operation (pre : Prepared p v s)
    (missing : (Destructuring.bindValue p.pattern v).run s = none) : ¬ Success p :=
  rejected (AsyncPatternThrow.Program.without_throw (unknown_not_failure pre missing))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncPatternThrow.lexAll strict effective ts ∧
    AsyncPatternThrow.parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {raw : String} :
    Pass strict raw ↔ AsyncPatternThrow.Pass strict raw :=
  ⟨fun ⟨ts,q,l,r,h⟩ => ⟨ts,q,l,r,success_iff.mp h⟩,
   fun ⟨ts,q,l,r,h⟩ => ⟨ts,q,l,r,success_iff.mpr h⟩⟩

theorem pass {src header body : String} {tokens : AsyncPatternThrow.Tokens}
    {p : AsyncPatternThrow.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : AsyncPatternThrow.lexAll body = .ok tokens)
    (parsed : AsyncPatternThrow.parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith AsyncPatternThrow.lexAll bind comment tokenized strict,
    parsed,(check_iff p).mp checked⟩

theorem Pass.effects {strict : Bool} {raw : String} (h : Pass strict raw) :
    ∃ ts q halted last, LexedWith AsyncPatternThrow.lexAll strict raw ts ∧
      AsyncPatternThrow.parse ts = some q ∧ Evaluates q halted last ∧
      AsyncPatternThrow.Post q halted ∧ Shared q last ∧ last = finalState q halted := by
  obtain ⟨ts,q,lex,parsed,halted,last,run⟩ := h
  obtain ⟨ok,eq⟩ := execution_iff.mp run
  exact ⟨ts,q,halted,last,lex,parsed,run,AsyncPatternThrow.effects ok,
    (shared_iff run).mpr rfl,eq⟩

end JsProof.Test262.AsyncPatternThrowComposition
