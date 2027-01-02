import JModelIteratorTrialLoop

/-!
Replace the loose creation condition by actual setup and per-attempt allocations when replaying the checker. The entry program is the very one read from the supplied body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrial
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
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
open IteratorLazy (Source Trial Failure)
open IteratorClassFields (Plain static_iff field_iff)
open IteratorPlan (Apply)
open IteratorProxyValue (customId)
variable {field : Field} {code : Failure} {source : Source} {q : Trial} {a : Apply}
  {items : List Apply} {u z : Memory}
open IteratorProxyValue (home)

def Checked (p : IteratorLazy.Program) :=
  ∃ s h t u, Ends (setup (some p.trial.field) p.shared) home s h ∧
    Ends (IteratorDense.methods p.actions) h () t ∧ IteratorDense.Domain p.shared p.inputs ∧
    Ends (schedule s p.trial p.actions) t () u

theorem check_iff {p : IteratorLazy.Program} :
    Checked p ↔ IteratorLazy.check p = true := by
  constructor
  · rintro ⟨s,h,t,u,boot,methods,domain,loop⟩
    have start := Flow.Linear.trace_iff.mp boot
    rw [setup_eq] at start
    rw [IteratorLazy.check,IteratorLazy.execute,start]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [IteratorDense.methods_checked.mp methods]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [IteratorDense.domain_checked.mp domain]
    rw [show (guard (true = true) : Option Unit) = some () from rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [schedule_iff.mp loop]
    rfl
  · intro ok
    cases eq : IteratorLazy.execute p with
    | none => rw [IteratorLazy.check,eq] at ok; cases ok
    | some u =>
      obtain ⟨⟨s,h⟩,init,rest⟩ := Assign.bind_some_iff.mp eq
      obtain ⟨t,allocated,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,tested,ran⟩ := Assign.bind_some_iff.mp rest
      exact ⟨s,h,t,u,Flow.Linear.trace_iff.mpr ((setup_eq _ _ _).trans init),
        IteratorDense.methods_checked.mpr allocated,
        IteratorDense.domain_checked.mpr (GeneratorMeta.guarded tested),schedule_iff.mpr ran⟩

theorem conservative {p : IteratorLazy.Program} (ok : Checked p) : Original p := by
  obtain ⟨s,h,t,u,boot,methods,domain,loop⟩ := ok
  rw [relation,Flow.Linear.runs_iff,setup_eq] at boot
  exact ⟨s,h,t,u,ready_iff.mpr (IteratorLazy.ready boot),methods,domain,project_all loop⟩

def Exact (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith IteratorLazy.lexAll strict src ts ∧
    IteratorLazy.parse ts = some p ∧ Checked p

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    IteratorLazy.Pass strict src := by
  obtain ⟨ts,p,lex,parse,ran⟩ := ok
  exact ⟨ts,p,lex,parse,original_iff.mpr (conservative ran)⟩

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens}
    {p : IteratorLazy.Program} (joined : src = header ++ body)
    (comment : headerOK header = true) (lex : IteratorLazy.lexAll body = .ok ts)
    (parsed : IteratorLazy.parse ts = some p)
    (accepted : IteratorLazy.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  ⟨ts,p,lexedWith IteratorLazy.lexAll joined comment lex strict,parsed,check_iff.mpr accepted⟩

end JsProof.JSCert.Registered.IteratorTrial
