import FlowBlockLeaveProgram

/-!
Both independent strictness modes must complete. A successful command
series also exposes the exact outer state after every transfer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockLeaveComposition
open Flow.Linear
open GeneratorMeta (V num)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open BlockBindings (Cmd Exit restore)
open BlockBindingsComposition (load load_eq run run_iff)
open BlockLeave (Frame Middle Counted)
variable {s t u : Frame} {cmd : Cmd} {c : Exit} {x : String} {z : V}
  {p : BlockLeave.Program} {strict : Bool} {m : Middle} {loop : Counted} {n : Nat}

open BlockLeave (lex parse check)
def Observed (p : BlockLeave.Program) :=
  ∀ strict, ∃ v, Trace (evaluate p) (BlockBindings.initial strict) () v

theorem observed_iff : Observed p ↔ ∀ mode, ∃ v, BlockLeave.Effects mode p v :=
  forall_congr' fun _ => exists_congr fun _ => evaluate_iff

theorem check_iff : check p = true ↔ Observed p :=
  BlockLeave.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ BlockLeave.Pass strict src := by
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
  BlockLeave.replay (pass_iff.mp ok)

theorem effects {src} (ok : Pass strict src) :
    ∃ ts p g s t u, LexedWith lex strict src ts ∧ BlockLeave.Read.script ts = some (p,[]) ∧
      0 < p.probes ∧ Trace (before p) g () s ∧ Trace (cross p.middle) s () t ∧
      Trace (ordinary p.after) t () u ∧ t.env.active = s.env.active ∧
      u.env.active = t.env.active ∧ (restore g u).env.memory = u.env.memory := by
  obtain ⟨ts,p,g,s,t,u,lexed,parsed,positive,path,first,last⟩ :=
    BlockLeave.Pass.effects (pass_iff.mp ok)
  exact ⟨ts,p,g,s,t,u,lexed,parsed,positive,before_iff.mpr path.before,
    cross_iff.mpr path.cross,ordinary_iff.mpr path.after,first,last,rfl⟩

end JsProof.Test262.BlockLeaveComposition
