import FlowClassRegExpTwice

/-! Chain test and exec on a single literal. The intermediate state
    includes the first call's lastIndex write, even with equal arguments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompare.TwiceFlow
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpOperand (Operand)
open RegExpCursor (Context Invoked)
open RegExpCursor.CursorFlow (member member_iff evaluate evaluate_effect launch launched Trace)

def twice (v : Option V) (a b : Use) (c : Context) : Code Unit :=
  (tested c v a).bind fun yes =>
    (executed c v b).bind fun answer => expectTrue (decide (nonNull answer = some yes))

theorem twice_iff {v a b c h u} : Runs machine (twice v a b c) h () u ↔ Compared c h v a b u := by
  rw [twice,Runs.bind_iff]
  constructor
  · rintro ⟨yes,t,first,rest⟩
    obtain ⟨answer,w,second,check⟩ := Runs.bind_iff.mp rest
    obtain ⟨agreed,rfl⟩ := (Confirms.test _ _).run.mp check
    exact ⟨yes,t,answer,tested_iff.mp first,executed_iff.mp second,of_decide_eq_true agreed⟩
  rintro ⟨yes,t,answer,first,second,agreed⟩
  exact ⟨yes,t,tested_iff.mpr first,.bind (executed_iff.mpr second)
    ((Confirms.test _ _).run.mpr ⟨decide_eq_true agreed,rfl⟩)⟩

theorem disagreement {v a b c h yes t answer u}
    (first : Invoked c .test h (Use.eval v a) (.normal (.primitive (.flag yes)),t))
    (second : Invoked c .exec t (Use.eval v b) (.normal answer,u))
    (diff : nonNull answer ≠ some yes) : effect (twice v a b c) h = none := by
  rw [twice,sequence,Flow.Linear.runs_iff.mp (tested_iff.mpr first)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,Flow.Linear.runs_iff.mp (executed_iff.mpr second)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [decide_eq_false diff]
  rfl

def program (p : Program) : Code Unit :=
  (store p.stored).bind fun v => launch p.literal (twice v p.first p.second)

def Complete (p : Program) :=
  ∃ u, Trace (RegExpOperand.start p.hoisted) (program p) u

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,ran⟩
    obtain ⟨v,t,first,done⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp ran)
    have stored := Flow.Linear.runs_iff.mp first
    rw [store_effect] at stored
    exact ⟨v,t,u,stored,twice_iff.mp (launched.mp (Flow.VM.execution_iff.mpr done))⟩
  rintro ⟨v,t,u,stored,last⟩
  refine ⟨u,Flow.VM.execution_iff.mpr (.bind (a := v) (u := t) ?_ ?_)⟩
  · rw [Flow.Linear.runs_iff,store_effect]
    exact stored
  exact Flow.VM.execution_iff.mp (launched.mpr (twice_iff.mpr last))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCompare.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCompare.TwiceFlow
