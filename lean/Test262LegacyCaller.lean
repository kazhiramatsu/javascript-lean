import Test262LegacyCallerRead

/-! A certificate for the Test262 caller feature requires success on
both supported paths. The standard throwing accessor cannot certify a
successful Script. This is a theorem about explicit host behavior. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.LegacyCaller
open Objects DescriptorScripts

theorem direct_stack (p : Program) :
    run .active false p = reenter p p.form.receiver := by
  rw [run,query,ArgumentProbes.callee_sloppy]
  rfl

theorem absent_stack (p : Program) :
    run .missing false p = some ⟨1,none,[.inner,.outer],p.fallback⟩ := by
  rw [run,query,ArgumentProbes.callee_sloppy]
  rfl

theorem restricted_stack (p : Program) :
    run .restricted false p = none := by
  rw [run,query,ArgumentProbes.callee_sloppy]
  rfl

theorem strict_stack (h : Host) (p : Program) :
    run h true p = none := by
  rw [run,query,ArgumentProbes.callee_strict]

theorem detached_receiver (p : Program) (flag : p.supplied = true) :
    reenter p .callee = some ⟨2,some .callee,[.outer,.inner,.outer],p.onReturn⟩ ∧
    reenter p .bare = some ⟨2,some .bare,[.outer,.inner,.outer],p.onReturn⟩ := by
  rw [reenter,reenter,flag]
  exact ⟨rfl,rfl⟩

theorem no_standard_pass (strict : Bool) (p : Program) :
    checkOne .restricted strict p = false := by
  cases strict with
  | false => rw [checkOne,restricted_stack]; exact Bool.and_false _
  | true => rw [checkOne,strict_stack]; exact Bool.and_false _

def Completes (strict helper : Bool) (p : Program) : Prop :=
  strict = false ∧ helper = false ∧ p.beginValue = false ∧
  run .active strict p = some ⟨2,some p.form.receiver,[.outer,.inner,.outer],true⟩ ∧
  run .missing strict p = some ⟨1,none,[.inner,.outer],true⟩ ∧
  run .restricted strict p = none

theorem accepted {strict : Bool} {p : Program} (ok : accepts strict p = true) :
    Completes strict false p := by
  rw [accepts,Bool.and_eq_true] at ok
  obtain ⟨live,absent⟩ := ok
  rw [checkOne,Bool.and_eq_true,Bool.not_eq_true'] at live
  obtain ⟨empty,good⟩ := live
  cases strict with
  | true => rw [strict_stack] at good; cases good
  | false =>
    rw [direct_stack,reenter] at good
    rw [checkOne,Bool.and_eq_true,absent_stack] at absent
    have hit : p.fallback = true := absent.2
    refine ⟨rfl,rfl,empty,?_,?_,restricted_stack p⟩
    · rw [direct_stack,reenter]
      cases eq : p.supplied with
      | false => rw [eq] at good; cases good
      | true =>
        rw [eq] at good
        have set : p.onReturn = true := good
        rw [set]
        rfl
    · rw [absent_stack,hit]

theorem sound {m : Modes} {helper : Bool} {p : Program} (ok : check m helper p = true)
    (strict : Bool) (required : m.includes strict = true) : Completes strict helper p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨rfl,sloppy⟩,exactMode⟩ := ok
  apply accepted
  cases strict
  · rw [required] at sloppy
    exact sloppy
  · rw [required] at exactMode
    exact exactMode

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ Completes strict helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Option Program}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parseProgram ts = p)
    (evaluated : p.any (check m helper) = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  cases p with
  | none => cases evaluated
  | some actual =>
    exact ⟨ts,actual,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
      sound (p := actual) (m := m) (helper := helper) evaluated strict required⟩

end JsProof.Test262.LegacyCaller
