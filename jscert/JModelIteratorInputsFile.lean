import JModelIteratorInputsTrace

/-!
Require static intrinsic reads and the entire completion trace in addition to the source relation. The parser and the checked program are the existing replay inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorInputVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom Request Wanted Statement first second hooks)
open IteratorApply (heap demand demand_iff dispatch dispatch_iff)
open IteratorPlan (iterProto)
variable {q : Request} {s u z : IteratorApply.Env} {v : V} {xs : List V}
def Checked (p : IteratorInputs.Program) :=
  ∃ s u log, Ends (setup p.setup) initial () s ∧ Ends (schedule p.commands) s log u ∧
    log.length = p.commands.length

theorem check_iff {p : IteratorInputs.Program} :
    Checked p ↔ IteratorInputs.check p = true := by
  constructor
  · rintro ⟨s,u,log,boot,ran,_⟩
    rw [IteratorInputs.check,setup_iff.mp boot,Option.bind_some,run_iff.mp ⟨log,ran⟩]
    rfl
  · intro accepted
    unfold IteratorInputs.check at accepted
    cases pre : IteratorInputs.beginScript p.setup with
    | none => rw [pre] at accepted; cases accepted
    | some s =>
      rw [pre,Option.bind_some] at accepted
      cases post : IteratorInputs.run s p.commands with
      | none => rw [post] at accepted; cases accepted
      | some u =>
        obtain ⟨log,ran⟩ := run_iff.mpr post
        exact ⟨s,u,log,setup_iff.mpr pre,ran,length ran⟩

theorem project_trace {cs : List IteratorInputs.Statement} {log : Events}
    (ran : Ends (schedule cs) s log u) : Series.Path observation s cs u := by
  induction cs generalizing s log with
  | nil => cases relation.mp ran; exact Series.empty.mpr rfl
  | cons cmd rest ih =>
    obtain ⟨v,t,es,first,last,_⟩ := Flow.Events.cons.mp (relation.mp ran)
    obtain ⟨exit,r,call,seen⟩ := AsyncMachine.bind.mp (relation.mpr first)
    obtain ⟨_,_,rfl,rfl⟩ := validate_iff.mp seen
    exact Series.cons.mpr ⟨_,⟨_,project call,seen⟩,ih (relation.mpr last)⟩

def Exact (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith IteratorInputs.lexAll strict src ts ∧
    IteratorInputs.parse ts = some p ∧ Checked p

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    IteratorInputs.Pass strict src := by
  obtain ⟨ts,p,lex,parse,s,u,_,boot,ran,_⟩ := ok
  exact ⟨ts,p,lex,parse,original_iff.mpr ⟨s,u,boot,project_trace ran⟩⟩

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens}
    {p : IteratorInputs.Program} (joined : src = header ++ body)
    (comment : headerOK header = true) (lex : IteratorInputs.lexAll body = .ok ts)
    (parsed : IteratorInputs.parse ts = some p)
    (accepted : IteratorInputs.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  ⟨ts,p,lexedWith IteratorInputs.lexAll joined comment lex strict,parsed,check_iff.mpr accepted⟩

end JsProof.JSCert.Registered.IteratorInputVM
