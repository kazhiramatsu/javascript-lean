import JModelUint8Suite

/-!
Connect the ordered codec harness to its own source reader. A model
supplies the VM implementation of one operation. This adapter keeps
the helper flag, the nonempty requirement and the actual output log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8SuiteFile
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Uint8Suite (Log Method Implements)
variable {A T W Q R : Type} {array strict : Bool} {src : String} {p : Suite A}
  {op : Uint8Suite.Method A} {spec : A → Output → Prop}

theorem models {eval : A → Option Output}
    (step : ∀ x s, effect (op x) s = (eval x).map fun out => (out,s))
    (valid : ∀ {x out}, eval x = some out ↔ spec x out) : Implements op spec := by
  intro x s out t
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,step,← valid]
  cases eval x with
  | none => exact ⟨fun h => (nomatch h),fun ⟨h,_⟩ => nomatch h⟩
  | some y =>
    change some (y,s) = _ ↔ _
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    exact and_congr Iff.rfl eq_comm

def Evidence (op : Uint8Suite.Method A) (array : Bool) (p : Suite A) :=
  helper p = array ∧ p.isEmpty = false ∧ ∃ t, Ends (Uint8Suite.run op p) [] () t

theorem evidence_iff (h : Implements op spec) :
    Evidence op array p ↔ helper p = array ∧ p.isEmpty = false ∧ Executed spec p :=
  and_congr Iff.rfl (and_congr Iff.rfl (Uint8Suite.suite_iff h))

theorem file {sys : Flow.System W Q R} {s : W}
    {lex : String → JsProof.Result T} {parse : T → Option (Suite A)} (h : Implements op spec) :
    (∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      helper p = array ∧ p.isEmpty = false ∧ Executed spec p) ↔
      Accepted sys s lex parse strict src (Evidence op array) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,ok⟩ => ⟨ts,p,l,r,(evidence_iff h).mpr ok⟩,
    fun ⟨ts,p,l,r,ok⟩ => ⟨ts,p,l,r,(evidence_iff h).mp ok⟩⟩

theorem each (h : Implements op spec) (ok : Evidence op array p)
    (q : Probe A) (mem : q ∈ p) :
    ∃ out, Ends (op q.input) [] out [] ∧ Observed q.claim out := by
  obtain ⟨out,ran,observed⟩ := ((evidence_iff h).mp ok).2.2.each mem
  exact ⟨out,h.mpr ⟨ran,rfl⟩,observed⟩

end JsProof.JSCert.Registered.Uint8SuiteFile
