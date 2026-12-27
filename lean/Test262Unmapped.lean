import Test262UnmappedRules

/-! Source to result for calls with non-simple parameters, strict
immediate invocations and deletion of a fresh arguments binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.UnmappedScripts
open DescriptorScripts

def parseProgram := Read.program

def Completes (helper strict : Bool) : Program → Prop
  | .nonSimple p => p.admissible = true ∧ Returns strict p
  | .directive p => ∀ mode, (Destructuring.Write.Modes.strict).includes mode = true →
      ArgumentScripts.Completes mode helper p
  | .deletion expected => strict = false ∧ expected = false

theorem accepts_iff {helper strict : Bool} {p : Program} :
    accepts helper strict p = true ↔ Completes helper strict p := by
  cases p with
  | nonSimple => exact checkCall_iff
  | directive => exact ArgumentScripts.check_iff
  | deletion expected =>
    rw [accepts,remove_result,Completes,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true']

theorem check_iff {m : Modes} {helper : Bool} {p : Program} :
    check m helper p = true ↔
      ∀ strict, m.includes strict = true → Completes helper strict p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨sloppy,strict⟩ mode required
    apply accepts_iff.mp
    cases mode
    · rw [required] at sloppy
      exact sloppy
    · rw [required] at strict
      exact strict
  · intro ok
    have holds : ∀ strict, (!m.includes strict || accepts helper strict p) = true := by
      intro strict
      cases test : m.includes strict with
      | true => exact accepts_iff.mpr (ok strict test)
      | false => rfl
    exact ⟨holds false,holds true⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ Completes helper strict p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Option Program}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parseProgram ts = p)
    (evaluated : p.any (check m helper) = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  cases p with
  | none => cases evaluated
  | some actual =>
    exact ⟨ts,actual,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
      (check_iff (p := actual) (m := m) (helper := helper)).mp evaluated strict required⟩

theorem Completes.effects {p : Call} {helper strict : Bool}
    (ok : Completes helper strict (.nonSimple p)) :
    ∃ first last, Entered p first ∧ ArgumentScripts.Steps strict false first p.code last ∧
      last.id = first.id ∧ first.links = [] ∧ last.links = [] := by
  obtain ⟨_,first,last,_,_,entry,steps,_⟩ := ok
  exact ⟨first,last,entry,steps,steps.identity,entry.unmapped,no_aliases entry steps⟩

theorem Completes.directive_unmapped {p : ArgumentScripts.Program} {helper strict : Bool}
    (ok : Completes helper strict (.directive p)) :
    ∃ last, ArgumentScripts.Executed true helper p last ∧ last.links = [] := by
  obtain ⟨_,last,ran⟩ := ok true rfl
  exact ⟨last,ran,ran.no_strict_aliases⟩

end JsProof.Test262.UnmappedScripts
