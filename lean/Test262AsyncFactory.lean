import Test262AsyncFactoryRead

/-!
Source and selected harness are checked independently. Positive
scripts without realm transfer have a complete trace of source checks,
a dedicated missing-binding assertion, or the fixed constructor helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFactory
def Pass (required : Policy) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    policy p = some required ∧ Success p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {required : Policy}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : checkFor required p = true) (strict : Bool) :
    Pass required strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,check_iff.mp ok⟩

theorem Pass.replay {required strict effective} (h : Pass required strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      checkFor required p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,check_iff.mpr ok⟩

theorem Pass.observed {required strict effective}
    (h : Pass required strict effective)
    (ordinary : required = .property ∨ required = .dynamic) :
    ∃ ts ops es t, LexedWith lexAll strict effective ts ∧ parse ts = some (.commands ops) ∧
      policy (.commands ops) = some required ∧ ops.any Instruction.observes = true ∧
      Ran (initial (helpers ops)) ops (es,t) ∧ es.length = (ops.filter Instruction.observes).length ∧
      execute (initial (helpers ops)) ops = some (es,t) := by
  obtain ⟨ts,p,lex,read,mode,ok⟩ := h
  cases p with
  | commands ops =>
    obtain ⟨seen,es,t,run,complete⟩ := ok
    exact ⟨ts,ops,es,t,lex,read,mode,seen,run,complete,execute_iff.mpr run⟩
  | _ => cases ordinary with
    | inl prop => rw [prop] at mode;cases mode
    | inr dyn => rw [dyn] at mode;cases mode

theorem commands_policy {ops : List Instruction} {p : Policy}
    (ok : policy (.commands ops) = some p) :
    p = .property ∨ p = .dynamic ∨ p = .plain := by
  rw [policy] at ok
  cases dp : ops.any Instruction.property <;> cases dd : ops.any Instruction.dynamic <;>
    rw [dp,dd] at ok <;> cases ok
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)
  · exact .inl rfl

theorem Pass.intrinsic {strict effective} (h : Pass .intrinsic strict effective) :
    ∃ ts, LexedWith lexAll strict effective ts ∧ parse ts = some .intrinsic ∧
      Success .intrinsic := by
  obtain ⟨ts,p,lex,read,mode,ok⟩ := h
  cases p with
  | commands =>
    rcases commands_policy mode with a | a | a <;> cases a
  | intrinsic => exact ⟨ts,lex,read,ok⟩
  | _ => cases mode

theorem Pass.realm {strict effective} (h : Pass .realm strict effective) :
    ∃ ts tests t, LexedWith lexAll strict effective ts ∧ parse ts = some (.realm tests) ∧
      tests ≠ [] ∧ Foreign.Runs Foreign.fresh tests t (tests.map Foreign.expected) ∧
      Foreign.run Foreign.fresh tests = some (t,tests.map Foreign.expected) ∧
      (tests.map Foreign.expected).length = tests.length := by
  obtain ⟨ts,p,lex,read,mode,ok⟩ := h
  cases p with
  | commands =>
    rcases commands_policy mode with a | a | a <;> cases a
  | realm tests =>
    obtain ⟨ne,t,run,complete⟩ := ok
    exact ⟨ts,tests,t,lex,read,ne,run,Foreign.run_iff.mpr run,complete⟩
  | _ => cases mode

theorem Pass.plain {strict effective} (h : Pass .plain strict effective) :
    ∃ ts, LexedWith lexAll strict effective ts ∧
      ((parse ts = some .missing ∧
        getValue (initial .plain) "AsyncFunction" = some .referenceError) ∨
       (∃ ops es t, parse ts = some (.commands ops) ∧ policy (.commands ops) = some .plain ∧
          ops.any Instruction.observes = true ∧ Ran (initial (helpers ops)) ops (es,t) ∧
          es.length = (ops.filter Instruction.observes).length)) := by
  obtain ⟨ts,p,lex,read,mode,ok⟩ := h
  refine ⟨ts,lex,?_⟩
  cases p with
  | commands ops =>
    obtain ⟨seen,es,t,run,complete⟩ := ok
    exact .inr ⟨ops,es,t,read,mode,seen,run,complete⟩
  | missing => exact .inl ⟨read,ok.2.2⟩
  | _ => cases mode

end JsProof.Test262.AsyncFactory
