import FlowAsyncDelegateProgram

/-! Preserve the original lexer, parser, script mode and observer.
    The only success condition after parsing is one execution of the
    compiled program on the shared VM. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

def Success (p : AsyncDelegate.Program) : Prop :=
  ∃ receipt world, Evaluates p receipt world

theorem success_iff {p : AsyncDelegate.Program} :
    Success p ↔ p.Passes := by
  constructor
  · rintro ⟨r,w,run⟩
    exact ⟨_,_,_,_,_,(execution_iff.mp run).1⟩
  · rintro ⟨o,t,c,s,last,ok⟩
    exact ⟨⟨o,s,t,c,(responses t c).map Step.turn⟩,⟨t.final,last,[]⟩,
      execution_iff.mpr ⟨ok,rfl,rfl⟩⟩

theorem check_iff (p : AsyncDelegate.Program) :
    p.check = true ↔ Success p :=
  p.check_iff.trans success_iff.symm

theorem impossible {p : AsyncDelegate.Program} (bad : p.check = false) :
    ∀ n r w, Flow.run expansion n (compile p) (first p) ≠ .done r w := by
  intro n r w done
  have yes := (check_iff p).mpr ⟨r,w,executable.mpr ⟨n,done⟩⟩
  cases bad.symm.trans yes

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncDelegate.lexAll strict effective ts ∧
    AsyncDelegate.parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncDelegate.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,success⟩
    exact ⟨_,_,lex,parsed,success_iff.mp success⟩
  · rintro ⟨_,_,lex,parsed,success⟩
    exact ⟨_,_,lex,parsed,success_iff.mpr success⟩

theorem pass {src header body : String} {tokens : AsyncDelegate.Tokens}
    {p : AsyncDelegate.Program} (bind : src = header ++ body)
    (comment : headerOK header = true) (tokenized : AsyncDelegate.lexAll body = .ok tokens)
    (parsed : AsyncDelegate.parse tokens = some p) (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith _ bind comment tokenized strict,parsed,(check_iff p).mp checked⟩

theorem Pass.effects {strict : Bool} {source : String} (h : Pass strict source) :
    ∃ ts p r w, LexedWith AsyncDelegate.lexAll strict source ts ∧
      AsyncDelegate.parse ts = some p ∧ Evaluates p r w ∧
      AsyncDelegate.Post p r.origin r.result r.observer r.opening w.machine ∧
      Drains r.result.final r.opening (r.result.timeline r.observer) w.machine ∧
      w = ⟨r.result.final,w.machine,[]⟩ := by
  obtain ⟨ts,p,lex,read,r,w,run⟩ := h
  exact ⟨ts,p,r,w,lex,read,run,post run,complete_queue run,(execution_iff.mp run).2.2⟩

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.success_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.check_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.impossible
#print axioms JsProof.Test262.AsyncDelegateComposition.pass_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.pass
#print axioms JsProof.Test262.AsyncDelegateComposition.Pass.effects
