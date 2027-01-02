import FlowClassStringPatternObjectDispatch
import FlowClassStringPatternExpected

/-! Observe the actual result or thrown value, then continue with
    the same receiver and pattern on the new heap. Only field reads
    need a result object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternObject.ObjectFlow
open Objects
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open StringPattern (Method initial)
open StringPattern.PatternFlow (convert convert_iff select selected_iff invokePlan invoked_iff)
open StringPatternBuild.BuildFlow (construct construct_iff)
open StringPatternMethods (Methods)
open Values (Text)

open RegExpMatch.AccessFlow (load)
open StringPatternValues.ValueFlow (load_iff)

def see : Projection → Objects.Completion V → Code V
  | .result, .normal v => .done v
  | .field k, .normal (.object i) => load i (k.key 0)
  | .caught, .throwValue e => .done e
  | _, _ => .blocked "unexpected pattern outcome"

theorem see_iff {k c h v t} :
    Flow.Runs machine (see k c) h v t ↔ Observed k (c,h) v ∧ t = h := by
  constructor
  · intro ran
    cases k with
    | result =>
      cases c <;> cases ran
      exact ⟨.result,rfl⟩
    | caught =>
      cases c <;> cases ran
      exact ⟨.caught,rfl⟩
    | field =>
      cases c with
      | normal y =>
        cases y with
        | object i =>
          obtain ⟨read,fixed⟩ := load_iff.mp ran
          exact ⟨.field read,fixed⟩
        | _ => cases ran
      | _ => cases ran
  rintro ⟨seen,rfl⟩
  cases seen with
  | result | caught => exact .done
  | field read => exact load_iff.mpr ⟨read,rfl⟩

def command (x : Stored) (v : V) (r : Row) : Code Unit :=
  (request r.method x v).bind fun c =>
    (see r.projection c).bind fun y => expectTrue (ArraySearch.equal .indexOf y (.primitive r.want))

theorem command_iff {x v r h t} :
    Flow.Runs machine (command x v r) h () t ↔ Step x v h r t := by
  rw [command,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨c,u,act,rest⟩
    obtain ⟨y,w,read,done⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp done
    obtain ⟨seen,rfl⟩ := see_iff.mp read
    exact ⟨c,y,request_iff.mp act,seen,yes⟩
  rintro ⟨c,y,act,seen,yes⟩
  exact ⟨c,t,request_iff.mpr act,.bind (see_iff.mpr ⟨seen,rfl⟩) ((Confirms.test ..).run.mpr ⟨yes,rfl⟩)⟩

theorem rows_iff {x v h qs t} :
    Flow.Runs machine (Flow.Series.compile (command x v) qs) h () t ↔ Runs x v h qs t := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro ran; cases ran; exact .done
    intro seen; cases seen; exact .done
  | cons q qs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,first,rest⟩
      exact .more (command_iff.mp first) (ih.mp rest)
    intro seen
    cases seen with
    | more head rest => exact ⟨_,command_iff.mpr head,ih.mpr rest⟩

def program (p : Program) : Code Unit :=
  (init p.argument).bind fun x =>
    (receiver p.subject p.boxed).bind fun v => Flow.Series.compile (command x v) p.rows

def Complete (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,trace⟩
    obtain ⟨x,h,start,tail⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨v,t,got,rows⟩ := Flow.Runs.bind_iff.mp tail
    exact ⟨x,h,v,t,u,init_iff.mp start,receiver_iff.mp got,rows_iff.mp rows⟩
  rintro ⟨x,h,v,t,u,start,got,rows⟩
  exact ⟨u,Flow.VM.execution_iff.mpr (.bind (init_iff.mpr start)
    (.bind (receiver_iff.mpr got) (rows_iff.mpr rows)))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPatternObject.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringPatternObject.ObjectFlow
