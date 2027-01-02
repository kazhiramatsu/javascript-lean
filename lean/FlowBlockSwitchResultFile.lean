import FlowBlockRedeclareSwitch
import Test262BlockSwitchResult

/-!
A diagnostic for the two switch declarations. The VM computes
the same heap as the declaration profile. Here the strict declaration
returns empty and the web legacy declaration returns unused. No implicit
conversion turns that unused sentinel into a language value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockSwitchResultComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff done_iff unique)
open GeneratorMeta (V)
open BlockRedeclare (ScriptState clause fnValue post)
open BlockRedeclareComposition (origin switch switch_eq)
open BlockSwitchResult (Payload declaration update caseValue parse parsed_iff)
variable {strict fallback : Bool} {t : ScriptState} {out : Payload}

def run (strict fallback : Bool) : Code ScriptState Payload :=
  (switch strict fallback).bind fun _ => .done (update .undef (declaration strict))

theorem run_iff : Trace (run strict fallback) origin out t ↔
    BlockRedeclare.executeSwitch strict fallback = some t ∧ out = caseValue strict := by
  rw [run,then_iff]
  constructor
  · rintro ⟨u,path,endPath⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp endPath
    exact ⟨(switch_eq ..).symm.trans (store_trace.mp path),rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨t,store_trace.mpr ((switch_eq ..).trans h),done_iff.mpr ⟨rfl,rfl⟩⟩

theorem normal_iff {v : V} : Trace (run strict fallback) origin (.language v) t ↔
    t = post strict (.branch fallback) ∧ strict = true ∧ v = .undef := by
  rw [run_iff,(BlockSwitchResult.effects strict fallback).ran,Option.some.injEq,
    ← BlockSwitchResult.normal_iff]
  exact and_congr eq_comm eq_comm

theorem excluded (strict fallback : Bool) (t : ScriptState) :
    ¬ Trace (run strict fallback) origin (.language fnValue) t :=
  fun h => BlockSwitchResult.no_function strict (run_iff.mp h).2.symm

def Effects (strict fallback : Bool) :=
  Trace (run strict fallback) origin (if strict then .language .undef else .unused)
    (post strict (.branch fallback))

theorem effects_iff : Effects strict fallback ↔ BlockSwitchResult.Effects strict fallback := by
  constructor
  · intro hit
    obtain ⟨ran,boundary⟩ := run_iff.mp hit
    obtain ⟨chosen,pair,global⟩ := BlockRedeclare.switched strict fallback
    exact ⟨chosen,ran,pair,global,boundary.symm,fun h => excluded strict fallback _
      (run_iff.mpr ⟨ran,h.symm⟩)⟩
  · exact fun ok => run_iff.mpr ⟨ok.ran,ok.boundary.symm⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts fallback, LexedWith BlockRedeclare.lex strict src ts ∧
    parse ts = some fallback ∧ Effects strict fallback

theorem pass_iff {src} : Pass strict src ↔ BlockSwitchResult.Pass strict src := by
  constructor
  · rintro ⟨ts,k,input,parsed,ok⟩
    exact ⟨ts,k,input,parsed_iff.mp parsed,effects_iff.mp ok⟩
  · rintro ⟨ts,k,input,parsed,ok⟩
    exact ⟨ts,k,input,parsed_iff.mpr parsed,effects_iff.mpr ok⟩

theorem pass_both {raw header body : String} {ts fallback}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BlockRedeclare.lex body = .ok ts) (parsed : parse ts = some fallback)
    (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,fallback,lexedWith BlockRedeclare.lex bind comment tokens strict,
    parsed,effects_iff.mpr (BlockSwitchResult.effects strict fallback)⟩

theorem replay {src} (ok : Pass strict src) :
    ∃ ts fallback, LexedWith BlockRedeclare.lex strict src ts ∧ parse ts = some fallback ∧
      BlockSwitchResult.Effects strict fallback :=
  BlockSwitchResult.replay (pass_iff.mp ok)

end JsProof.Test262.BlockSwitchResultComposition
