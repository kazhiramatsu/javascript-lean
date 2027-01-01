import FlowAsyncSourceTextTrace

/-! Source bytes, policy and VM slot observations belong to one witness.
    The source-only path has no dynamic compilation event. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSourceTextComposition
open AsyncSourceText (Definition Binding Assertion Policy Address)
open Values (Text)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open AsyncSourceText (lexAll parse policy)

def Pass (required : Policy) (strict : Bool) (effective : String) : Prop :=
  ∃ stream p, LexedWith lexAll strict effective stream ∧ parse stream = some p ∧
    Success required p

variable {required : Policy} {strict : Bool} {effective : String}

theorem pass_iff : Pass required strict effective ↔
    AsyncSourceText.Pass required strict effective := by
  constructor
  · rintro ⟨stream,p,lex,read,h⟩
    exact ⟨stream,p,lex,read,success_iff.mp h⟩
  · rintro ⟨stream,p,lex,read,h⟩
    exact ⟨stream,p,lex,read,success_iff.mpr h⟩

theorem pass {src header body : String} {stream : AsyncSourceText.Stream}
    {p : AsyncSourceText.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok stream) (read : parse stream = some p)
    (ok : AsyncSourceText.checkFor required p = true) (strict : Bool) :
    Pass required strict (script strict src) :=
  ⟨stream,p,lexedWith lexAll bind comment tokens strict,read,checked.mp ok⟩

theorem Pass.effects (h : Pass required strict effective) :
    ∃ header body ts p t, effective = script strict (header ++ body) ∧
      headerOK header = true ∧ Negative.ascii (bytes body) = true ∧
      AsyncSourceText.Scanned false (bytes body) ts ∧ ts.render = (bytes body).map Char.toNat ∧
      parse ts = some p ∧ policy p = required ∧ Trace required p {} t ∧
      t.functions = p.definitions.map actual ∧ t.observations = p.checks.map claim ∧
      t.functions = t.observations ∧
      ∀ a ∈ p.checks, ∃ b ∈ p.definitions, b.name = a.name ∧
        b.value.available = true ∧ b.value.source.length = a.expected.length ∧
        ∀ i, Text.unitAt b.value.source i = Text.unitAt a.expected i := by
  obtain ⟨ts,p,⟨header,body,bind,comment,lex⟩,read,t,trace⟩ := h
  obtain ⟨mode,⟨_,ok⟩,_⟩ := trace_iff.mp trace
  obtain ⟨allocated,events,same⟩ := trace.logs
  obtain ⟨ascii,scan,exactText⟩ := AsyncSourceText.lex_lossless lex
  exact ⟨header,body,ts,p,t,bind,comment,ascii,scan,exactText,read,mode,trace,allocated,
    events,same,fun _ seen => ok.each seen⟩

end JsProof.Test262.AsyncSourceTextComposition
