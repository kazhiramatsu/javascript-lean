import FlowGlobalPrimitiveRun

/-!
A file certificate consists of an enabled mode and complete VM
traces for arbitrary call handlers and descriptor prototypes. Recover
the accepted source comparisons from any one completed trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalPrimitiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (define define_eq expect expected Hook)
open GlobalPrimitive (Variable Mode Field V Effect Fixed Assign Committed num kind
  root root_fixed declare declared_fixed setVar stored)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict : Bool} {call : Hook} {h t u : Store} {x : Reserved}
  {i : ObjectId} {proto : Option ObjectId} {v : V} {m : Mode}

open GlobalPrimitive (lex parse approved EvalVar)
variable {source : String}

structure Runs (m : Mode) (strict : Bool) (p : Script) : Prop where
  classified : p.mode = m
  enabled : m.allows strict = true
  execution : ∀ call proto, ∃ t, Executed strict call proto p t

theorem Runs.checks (ok : Runs m strict p) : p.Agrees := by
  obtain ⟨_,trace⟩ := ok.execution (fun _ _ _ h => (.typeError,h)) none
  exact ((run_iff (ok.classified.symm ▸ ok.enabled)).mp trace).1

theorem runs_iff : Runs m strict p ↔ GlobalPrimitive.Runs m strict p := by
  constructor
  · intro ok
    refine ⟨ok.classified,ok.enabled,ok.checks,?_⟩
    intro call proto
    obtain ⟨_,ran⟩ := ok.execution call proto
    exact ⟨_,((run_iff (ok.classified.symm ▸ ok.enabled)).mp ran).2⟩
  · intro ok
    refine ⟨ok.classified,ok.enabled,?_⟩
    intro call proto
    obtain ⟨_,effects⟩ := ok.execution call proto
    exact ⟨_,(run_iff (ok.classified.symm ▸ ok.enabled)).mpr ⟨ok.checks,effects⟩⟩

theorem approved_iff (yes : m.allows strict = true) :
    approved m p = true ↔ Runs m strict p :=
  (GlobalPrimitive.approved_iff yes).trans runs_iff.symm

def Pass (m : Mode) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs m strict p

theorem pass_iff : Pass m strict source ↔ GlobalPrimitive.Pass m strict source :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => runs_iff

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved m p = true) (strict : Bool) (enabled : m.allows strict = true) :
    Pass m strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(approved_iff enabled).mp ok⟩

theorem Pass.replay (ok : Pass m strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      m.allows strict = true ∧ approved m p = true :=
  (pass_iff.mp ok).replay

theorem Pass.strict_refusal (ok : Pass .strict true source) (call : Hook) :
    ∃ ts v t, LexedWith lex true source ts ∧ parse ts = some (.throughAlias v) ∧
      Trace (alias call v) (root .undef) () t ∧
      Committed .undef .global (.object 0) (declare .undef .global) t ∧
      Assign .undef t 0 true (num v) call (.typeError,t) ∧
      Objects.Get call t 0 GlobalPrimitive.Name.undef.key (.object 0) 1 (.normal .undef,t) := by
  obtain ⟨ts,v,t,spell,parsed,saved,write,get⟩ := (pass_iff.mp ok).strict_refusal call
  have eq := committed_same saved (GlobalPrimitive.alias_strict (num v) .undef call).1 call
  exact ⟨ts,v,t,spell,parsed,alias_iff.mpr eq,saved,write,get⟩

theorem Pass.direct_value (ok : Pass .direct strict source) (call : Hook) :
    ∃ ts tag t, LexedWith lex strict source ts ∧
      parse ts = some (.evaluated tag (ascii "var x")) ∧
      Trace (direct strict) (root .undef) .undef t ∧
      EvalVar strict (ascii "var x") (.normal .undef,t) ∧ Fixed .undef t 0 := by
  obtain ⟨ts,tag,t,spell,parsed,eval,fixed⟩ := (pass_iff.mp ok).direct_value call
  have eq := (Prod.mk.inj eval.2.2.2.1).2
  subst t
  exact ⟨ts,tag,_,spell,parsed,trace_iff.mpr (direct_eq strict),eval,fixed⟩

end JsProof.Test262.GlobalPrimitiveComposition
