import FlowBlockBindingsRun

/-!
Keep the caller mode for the source and run the compiled body for both
strictness bits, just as in the original checker. Every recorded test
and closure call must occur. The final state and exit remain available
for inspecting a return value, the restored scope and fresh addresses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockBindingsComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open BlockBindings (State Cmd Op Exit Binder Literal restore)
open EvalLexical (select)
variable {s t u : State} {cmd : Cmd} {op : Op} {c : Exit} {x : String} {v : V}
  {p : BlockBindings.Program} {strict : Bool}

open BlockBindings (lex parse check initial tests calls response)

def Report (strict : Bool) (p : BlockBindings.Program) (c : Exit) (t : State) :=
  Trace (run (p.compile strict)) (initial strict) c t ∧ response p.expected c = true ∧
    tests t.log = p.code.probes ∧ calls t.log = p.code.closures

theorem report_iff : Report strict p c t ↔ BlockBindings.Trace strict p c t := by
  constructor
  · rintro ⟨exec,reply,count,nested⟩
    exact ⟨run_iff.mp exec,reply,count,nested⟩
  · intro ok
    exact ⟨run_iff.mpr ok.body,ok.responseChecked,ok.allTests,ok.invoked⟩

def Observed (p : BlockBindings.Program) := ∀ mode, ∃ c t, Report mode p c t

theorem observed_iff : Observed p ↔ ∀ mode, BlockBindings.Effects mode p :=
  forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ => report_iff

theorem check_iff : check p = true ↔ Observed p :=
  BlockBindings.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ BlockBindings.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  BlockBindings.replay (pass_iff.mp ok)

theorem effects {src} (ok : Pass strict src) :
    ∃ ts p c t, LexedWith lex strict src ts ∧ BlockBindings.Read.script ts = some (p,[]) ∧
      0 < p.count ∧ Report strict p c t ∧ t.env.active = [] ∧ t.strict = strict := by
  obtain ⟨ts,p,c,t,input,parsed,nonempty,w,scope,mode⟩ :=
    BlockBindings.Pass.effects (pass_iff.mp ok)
  exact ⟨ts,p,c,t,input,parsed,nonempty,report_iff.mpr w,scope,mode⟩

end JsProof.Test262.BlockBindingsComposition
