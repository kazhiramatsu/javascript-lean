import FlowClassStringPatternPairRequest
import FlowClassStringPatternObjectFile
import Test262StringPatternDirect

/-! A returned string expression and its function-valued subject
    both evaluate in the same heap used for the method lookup. The
    direct call can use either search or match. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternDirect.DirectFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringPattern (initial)
open StringPatternPair.PairFlow (Site immediate immediate_iff observation allocation request
  request_iff request_exact)
open Values (Text Datum)

open StringPatternPair.PairFlow (base base_iff checkedBase base_exact)

def input (checked : Bool) (site : Site) : Subject → Code V
  | .direct x => if checked then checkedBase x else base x
  | .immediate s =>
    (expectTrue (!checked || (StringPattern.charRange s && s.length ≤ 192))).bind fun _ =>
      (immediate site (.text s)).bind fun d => .done (.primitive d)

theorem returned_iff {checked site s v t} :
    Flow.Runs machine (input checked site (.immediate s)) initial v t ↔
      (!checked || (StringPattern.charRange s && s.length ≤ 192)) = true ∧
        Flow.Runs machine (StringPatternPair.PairFlow.create site) initial () t ∧
        v = .primitive (.text s) := by
  rw [input,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,confirm,tail⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp confirm
    obtain ⟨_,_,run,done⟩ := Flow.Runs.bind_iff.mp tail
    cases done
    obtain ⟨step,rfl⟩ := immediate_iff.mp run
    exact ⟨yes,step,rfl⟩
  rintro ⟨yes,step,rfl⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨yes,rfl⟩,.bind (immediate_iff.mpr ⟨step,rfl⟩) .done⟩

theorem input_iff {a v t} :
    (∃ site,Flow.Runs machine (input false site a) initial v t) ↔ Received a v t := by
  constructor
  · rintro ⟨site,run⟩
    cases a with
    | direct => exact .direct (base_iff.mp run)
    | immediate =>
      obtain ⟨_,step,rfl⟩ := returned_iff.mp run
      obtain ⟨_,free,held⟩ := observation.mp ⟨site,step⟩
      exact .immediate free held rfl
  intro ok
  cases ok with
  | direct got => exact ⟨.allocate,base_iff.mpr got⟩
  | immediate free held _ =>
    obtain ⟨site,step⟩ := observation.mpr ⟨_,free,held⟩
    exact ⟨site,returned_iff.mpr ⟨rfl,step,rfl⟩⟩

theorem input_exact {a v t} :
    Flow.Runs machine (input true .allocate a) initial v t ↔ receive a = some (v,t) := by
  cases a with
  | direct => exact base_exact
  | immediate s =>
    rw [returned_iff,allocation,receive]
    cases StringPattern.charRange s && decide (s.length ≤ 192) with
    | true =>
      constructor
      · rintro ⟨_,rfl,rfl⟩; rfl
      intro eq; cases eq; exact ⟨rfl,rfl,rfl⟩
    | false => exact ⟨fun bad => (by cases bad.1),fun bad => (by cases bad)⟩

def invoke (site : Site) (v : V) (x : Invocation) := request site x.method v x.arg

theorem invoke_iff {v x h out t} :
    (∃ site,Flow.Runs machine (invoke site v x) h out t) ↔ Called h v x out t :=
  request_iff

theorem invoke_exact {v x h out t} :
    Flow.Runs machine (invoke .allocate v x) h out t ↔ call h v x = some (out,t) := by
  rw [invoke,request_exact]
  constructor
  · rintro ⟨u,read,ran⟩
    rw [call,read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ran,decide_eq_true rfl]
    rfl
  intro ok
  obtain ⟨⟨c,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal val =>
    cases val with
    | object i =>
      obtain ⟨_,same,next⟩ := Assign.bind_some_iff.mp rest
      have eq : i = x.method.owner := of_decide_eq_true (GeneratorMeta.guarded same)
      subst i
      obtain ⟨⟨z,b⟩,ran,done⟩ := Assign.bind_some_iff.mp next
      cases z <;> cases done
      exact ⟨t,read,ran⟩
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.StringPatternDirect.DirectFlow
