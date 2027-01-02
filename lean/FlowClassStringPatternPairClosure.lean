import FlowClassStringPatternPairStart

/-! The concrete plan always appends one fresh closure. The older
    observational judgment only relates two queried node slots. The
    second variant is an explicit open boundary for that judgment,
    never used as an allocator by the checker or its trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternPair.PairFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (World operations)
open StringScripts.StringFlow (Code V basic basic_effect body body_effect operand operand_effect)
open StringPattern (initial)
open StringPattern.PatternFlow (receiver receiver_iff convert convert_iff)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open Values (Text Datum)

inductive Site
  | allocate
  | observe (i : ObjectId) (after : World)

def create : Site → Code Unit
  | .allocate => (StringScripts.StringFlow.allocate closure).bind fun _ => .done ()
  | .observe i u => .read fun h =>
    if h.node i = none ∧ u.node i = some closure then .write u (.done ())
    else .blocked "closure observation"

theorem allocation {h t} :
    Flow.Runs machine (create .allocate) h () t ↔ t = (h.allocate closure).2 := by
  rw [Flow.Linear.runs_iff]
  constructor <;> intro eq <;> cases eq <;> rfl

theorem observed_slot {i h u t} :
    Flow.Runs machine (create (.observe i u)) h () t ↔
      h.node i = none ∧ u.node i = some closure ∧ t = u := by
  rw [Flow.Linear.runs_iff,create,effect]
  by_cases ok : h.node i = none ∧ u.node i = some closure
  · rw [ite_eq_left ok]
    constructor
    · intro yes; cases yes; exact ⟨ok.1,ok.2,rfl⟩
    rintro ⟨_,_,rfl⟩; rfl
  rw [ite_eq_right ok]
  exact ⟨fun bad => (nomatch bad),fun ⟨a,b,_⟩ => False.elim (ok ⟨a,b⟩)⟩

theorem observation {h t} :
    (∃ atSite, Flow.Runs machine (create atSite) h () t) ↔
      ∃ i, h.node i = none ∧ t.node i = some closure := by
  constructor
  · rintro ⟨atSite,seen⟩
    cases atSite with
    | allocate =>
      rw [allocation.mp seen]
      exact ⟨_,h.allocate_fresh closure,h.node_allocate closure⟩
    | observe i t =>
      obtain ⟨fresh,held,rfl⟩ := observed_slot.mp seen
      exact ⟨i,fresh,held⟩
  rintro ⟨i,fresh,held⟩
  exact ⟨.observe i t,observed_slot.mpr ⟨fresh,held,rfl⟩⟩

def returning (d : Datum) : StringScripts.Body := ⟨none,.give (.atom (.datum d))⟩

def immediate (site : Site) (d : Datum) : Code Datum :=
  (create site).bind fun _ =>
    (body (returning d)).bind fun
    | .normal (.primitive x) => .done x
    | _ => .blocked "immediate primitive function"

theorem immediate_iff {site d h x t} :
    Flow.Runs machine (immediate site d) h x t ↔
      Flow.Runs machine (create site) h () t ∧ x = d := by
  rw [immediate,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,step,last⟩
    rw [Flow.Linear.runs_iff] at last
    change some (d,u) = some (x,t) at last
    cases last
    exact ⟨step,rfl⟩
  rintro ⟨step,rfl⟩
  exact ⟨(),t,step,Flow.Linear.runs_iff.mpr rfl⟩

def argument (site : Site) : Argument → Code Datum
  | .omitted | .declared _ => .done .undef
  | .primitive d => .done d
  | .immediate => immediate site .undef

theorem actual {a h d t} :
    Flow.Runs machine (argument .allocate a) h d t ↔ evaluate h a = (d,t) := by
  cases a with
  | immediate =>
    rw [argument,immediate_iff,allocation]
    constructor
    · rintro ⟨rfl,rfl⟩; rfl
    intro eq; cases eq; exact ⟨rfl,rfl⟩
  | _ => constructor <;> intro run <;> cases run <;> first | rfl | exact .done

theorem arguments {a h d t} :
    (∃ site, Flow.Runs machine (argument site a) h d t) ↔ Evaluated h a d t := by
  constructor
  · rintro ⟨site,ran⟩
    cases a with
    | omitted => cases ran; exact .omitted
    | declared => cases ran; exact .declared (StringPattern.uninitialized _)
    | primitive => cases ran; exact .primitive
    | immediate =>
      obtain ⟨fresh,rfl⟩ := immediate_iff.mp ran
      obtain ⟨i,free,held⟩ := observation.mp ⟨site,fresh⟩
      exact .immediate free held (empty_body _)
  intro seen
  cases seen with
  | omitted | primitive | declared => exact ⟨.allocate,.done⟩
  | immediate free held _ =>
    obtain ⟨site,fresh⟩ := observation.mpr ⟨_,free,held⟩
    exact ⟨site,immediate_iff.mpr ⟨fresh,rfl⟩⟩

end JsProof.Test262.StringPatternPair.PairFlow
