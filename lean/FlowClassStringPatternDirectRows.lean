import FlowClassStringPatternDirectCall

/-! For search compare the returned value. For match look up the
    first element. Loose equality is restricted to two numbers.
    The method is selected on each subsequent literal afresh. -/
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

open StringPatternObject (Observed project)
open StringPatternObject.ObjectFlow (see see_iff)
open StringPatternValues.ValueFlow (read_exact)

theorem project_exact {m x t y} :
    project (projectResult m) (.normal x,t) = some y ↔
      Observed (projectResult m) (.normal x,t) y := by
  refine ⟨StringPatternObject.observed,?_⟩
  cases m <;> intro eq <;> cases eq
  · rfl
  exact read_exact.mpr (by assumption)

theorem equal_iff {strict x expected} :
    equal strict x expected = true ↔ Equal strict x expected :=
  ⟨equal_ok,fun h => by cases h <;> assumption⟩

def command (site : Site) (v : V) (r : Test) : Code Unit :=
  (invoke site v r.invocation).bind fun x =>
    (see (projectResult r.invocation.method) (.normal x)).bind fun y =>
      expectTrue (equal r.strict y r.expected)

theorem command_runs {site v r h t} :
    Flow.Runs machine (command site v r) h () t ↔
      ∃ x y, Flow.Runs machine (invoke site v r.invocation) h x t ∧
        Observed (projectResult r.invocation.method) (.normal x,t) y ∧ Equal r.strict y r.expected := by
  rw [command,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨x,_,call,next⟩
    obtain ⟨y,_,read,test⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨seen,rfl⟩ := see_iff.mp read
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp test
    exact ⟨x,y,call,seen,equal_iff.mp ok⟩
  rintro ⟨x,y,act,read,ok⟩
  exact ⟨x,t,act,.bind (see_iff.mpr ⟨read,rfl⟩)
    ((Confirms.test ..).run.mpr ⟨equal_iff.mpr ok,rfl⟩)⟩

theorem command_iff {v r h t} :
    (∃ site,Flow.Runs machine (command site v r) h () t) ↔ Stepped h v r t := by
  constructor
  · rintro ⟨site,run⟩
    obtain ⟨x,y,act,read,ok⟩ := command_runs.mp run
    exact ⟨x,y,invoke_iff.mp ⟨site,act⟩,read,ok⟩
  rintro ⟨x,y,act,read,ok⟩
  obtain ⟨site,ran⟩ := invoke_iff.mpr act
  exact ⟨site,command_runs.mpr ⟨x,y,ran,read,ok⟩⟩

theorem command_exact {v r h t} :
    Flow.Runs machine (command .allocate v r) h () t ↔ step h v r = some t := by
  rw [command_runs]
  constructor
  · rintro ⟨x,y,act,read,ok⟩
    rw [step,invoke_exact.mp act]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [project_exact.mpr read]
    dsimp only [Option.bind_some]
    rw [equal_iff.mpr ok]
    rfl
  intro hit
  obtain ⟨⟨x,u⟩,act,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨y,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,eq,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨x,y,invoke_exact.mpr act,project_exact.mp read,equal_iff.mp (GeneratorMeta.guarded eq)⟩

abbrev Row := Text × Test

def more : List Row → List Site → Code Unit
  | [],[] => .done ()
  | (s,r)::rs,site::sites => (command site (.primitive (.text s)) r).bind fun _ => more rs sites
  | _,_ => .blocked "misaligned sites"

theorem more_iff {h rs t} :
    (∃ sites,Flow.Runs machine (more rs sites) h () t) ↔ Ran h rs t := by
  induction rs generalizing h with
  | nil =>
    constructor
    · rintro ⟨_ | _,run⟩ <;> cases run
      exact .done
    intro ok; cases ok; exact ⟨[],.done⟩
  | cons row rs ih =>
    obtain ⟨s,r⟩ := row
    constructor
    · rintro ⟨_ | ⟨site,sites⟩,run⟩
      · cases run
      obtain ⟨_,_,first,rest⟩ := Flow.Runs.bind_iff.mp run
      exact .more (command_iff.mp ⟨site,first⟩) (ih.mp ⟨sites,rest⟩)
    intro ok
    cases ok with
    | more first rest =>
      obtain ⟨site,start⟩ := command_iff.mpr first
      obtain ⟨sites,tail⟩ := ih.mpr rest
      exact ⟨site::sites,.bind start tail⟩

theorem more_exact {h rs t} :
    Flow.Runs machine (more rs (rs.map fun _ => .allocate)) h () t ↔ run h rs = some t := by
  induction rs generalizing h with
  | nil => constructor <;> intro eq <;> cases eq <;> first | rfl | exact .done
  | cons row rs ih =>
    obtain ⟨s,r⟩ := row
    rw [List.map_cons,more,Flow.Runs.bind_iff,run]
    constructor
    · rintro ⟨_,u,start,tail⟩
      rw [command_exact.mp start]
      exact ih.mp tail
    intro hit
    obtain ⟨u,head,rest⟩ := Assign.bind_some_iff.mp hit
    exact ⟨(),u,command_exact.mpr head,ih.mpr rest⟩

end JsProof.Test262.StringPatternDirect.DirectFlow
