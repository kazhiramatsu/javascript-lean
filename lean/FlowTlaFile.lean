import FlowTlaInstantiate
import Test262TlaPass

/-! Whole source equivalence uses an actual terminal clock. The
prior relation requires just the terminal observations. Reconstruction
retains the full starting and pre-delivery worlds and observable log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

def Trace (p : ModuleAwait.Program) (last : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (program p) empty)
    (Flow.VM.start (.done normal) last)

variable {p : ModuleAwait.Program} {s t last : World} {c : Clock}

theorem trace_iff : Trace p last ↔ ModuleAwait.execute p = some (normal,last) := by
  rw [Trace,Flow.Linear.trace_iff,execute_eq]

theorem Trace.unique (x : Trace p s) (y : Trace p t) : s = t :=
  congrArg Prod.snd (Option.some.inj ((trace_iff.mp x).symm.trans (trace_iff.mp y)))

theorem Trace.checked (h : Trace p last) : ModuleAwait.check p = true := by
  rw [ModuleAwait.check,trace_iff.mp h]

theorem rebuild (h : ModuleAwait.Success p s t c) :
    ∃ v actual, Flow.Runs machine (instantiate (p.collect {})) empty () s ∧
      Flow.Runs machine (run p) s (.fulfilled v) t ∧ Delivery t.clock normal actual ∧
      actual.reverse = c.reverse ∧ ModuleAwait.clean actual ∧ Trace p {t with clock := actual} := by
  obtain ⟨v,body⟩ := h.evaluated
  obtain ⟨actual,delivery,history,_⟩ := canonical h.observed
  have entry := instantiate_iff.mpr h.prepared
  have exec := Flow.VM.execution_iff.mp ((run_eq p).trace.mpr body)
  refine ⟨v,actual,entry,exec,delivery,history,delivery.observed.clean,?_⟩
  have valid : p.valid = true := (Bool.and_eq_true _ _).mpr ⟨h.hasAwait,h.declared⟩
  have initial : Flow.Runs machine (start p) empty () s := by
    rw [start,insist,valid,ite_eq_left (Eq.refl true)]
    exact entry
  apply Flow.VM.execution_iff.mpr
  refine Flow.Runs.bind_iff.mpr ⟨_,_,initial,
    Flow.Runs.bind_iff.mpr ⟨_,_,exec,?_⟩⟩
  exact (Flow.Linear.lift_iff clock).mpr ⟨Flow.VM.execution_iff.mp delivery,rfl⟩

theorem checked_iff : ModuleAwait.check p = true ↔ ∃ w, Trace p w := by
  constructor
  · intro ok
    obtain ⟨_,_,_,h⟩ := ModuleAwait.success ok
    obtain ⟨_,_,_,_,_,_,_,trace⟩ := rebuild h
    exact ⟨_,trace⟩
  · rintro ⟨_,trace⟩; exact trace.checked

theorem Trace.stages (trace : Trace p last) :
    ∃ entry before v, ModuleAwait.Success p entry before last.clock ∧
      Flow.Runs machine (instantiate (p.collect {})) empty () entry ∧
      Flow.Runs machine (run p) entry (.fulfilled v) before ∧
      Delivery before.clock normal last.clock ∧ {before with clock := last.clock} = last := by
  obtain ⟨s,t,c,h⟩ := ModuleAwait.success trace.checked
  obtain ⟨v,actual,start,body,delivery,_,_,full⟩ := rebuild h
  cases trace.unique full
  exact ⟨s,t,v,{h with observed := delivery.observed},start,body,delivery,rfl⟩

def Pass (source : String) : Prop :=
  ∃ header body ts p last, source = header ++ body ∧ headerOK header = true ∧
    ModuleAwait.lexAll body = .ok ts ∧ ModuleAwait.parse ts = some p ∧ Trace p last

theorem pass_iff {source : String} : Pass source ↔ ModuleAwait.Pass source := by
  constructor
  · rintro ⟨_,_,_,_,_,bind,comment,lex,parsed,trace⟩
    exact ModuleAwait.pass bind comment lex parsed trace.checked
  · rintro ⟨head,body,ts,p,_,_,_,bind,comment,lex,parsed,h,_⟩
    obtain ⟨_,_,_,_,_,_,_,trace⟩ := rebuild h
    exact ⟨head,body,ts,p,_,bind,comment,lex,parsed,trace⟩

theorem pass {source header body : String} {ts : ModuleAwait.Tokens} {p : ModuleAwait.Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (lex : ModuleAwait.lexAll body = .ok ts) (parsed : ModuleAwait.parse ts = some p)
    (evaluation : ModuleAwait.check p = true) : Pass source := by
  obtain ⟨last,trace⟩ := checked_iff.mp evaluation
  exact ⟨header,body,ts,p,last,bind,comment,lex,parsed,trace⟩

end JsProof.Test262.TlaComposition
