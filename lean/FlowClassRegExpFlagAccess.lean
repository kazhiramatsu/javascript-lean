import FlowClassRegExpFlagBorrow

/-! A fresh literal inherits its flag getter from the prototype while
    the internal slot belongs to the original receiver. A rejected
    pattern produces no allocation in this observation model. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagAccess.AccessFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence isolate isolate_eq Cell insist expectTrue Confirms)
open StringFlags (Scope Realm Literal prototype origin create reading)
open StringFlags.FlagFlow (handler handles)
open StringScripts (World)
open StringScripts.StringFlow (V)
open RegExpFlags (Flag)
open RegexpFlagProperty (Site)
open RegexpFlagProperty.FlagFlow (capture capture_iff)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)

def valueAt (i : ObjectId) (k : Key) : Plan (Objects.Completion V) := .read fun r =>
  heapCell.embed (Flow.OrdinaryAccess.get (handler r.scope) i k (.object i) 3)

theorem valueAt_effect (i k r) :
    effect (valueAt i k) r =
      (Objects.get (StringFlags.getter r.scope) r.heap i k (.object i) 3).map
        (fun p => (p.1,{r with heap := p.2})) := by
  rw [valueAt,effect,Cell.embedded,
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.get_iff (handles _) _ _ _ _)]
  rfl

def direct (rx : Literal) (f : Flag) (yes : Bool) : Plan Unit :=
  insist rx.valid <| (allocate rx.codes).bind fun i =>
    (valueAt i f.key).bind fun
    | .normal (.primitive (.flag b)) => expectTrue (decide (b = yes))
    | _ => .blocked "not a flag result"

theorem answer_iff {r rx f yes} (valid : Standard r) :
    Reads r rx f yes ↔ rx.codes.contains f.unit = yes := by
  have actual := reads valid rx f
  unfold Reads at actual ⊢
  generalize create r rx.codes = pair at actual ⊢
  rcases pair with ⟨i,s⟩
  constructor
  · rintro ⟨_,_,saw⟩
    have eq := (Objects.get_iff.mp actual.2.2).symm.trans (Objects.get_iff.mp saw)
    cases eq
    rfl
  intro eq
  exact eq ▸ actual

theorem direct_iff {r rx f yes t} (valid : Standard r) :
    Flow.Runs machine (direct rx f yes) r () t ↔
      StringFlags.permits rx.body = true ∧ Admissible rx.codes ∧ Reads r rx f yes ∧
      t = (create r rx.codes).2 := by
  rw [Flow.Linear.runs_iff,direct,← and_assoc (a := StringFlags.permits rx.body = true) (b := Admissible rx.codes),← valid_iff,answer_iff valid]
  cases permit : rx.valid with
  | false => exact ⟨fun no => (nomatch no),fun no => (nomatch no.1)⟩
  | true =>
    have seen := reads valid rx f
    unfold Reads at seen
    rw [insist,ite_eq_left rfl,sequence,allocate_effect]
    generalize create r rx.codes = recd at seen ⊢
    rcases recd with ⟨i,s⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,valueAt_effect,Objects.get_iff.mp seen.2.2]
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [← Flow.Linear.runs_iff,(Confirms.test _ _).run,decide_eq_true_iff]
    exact ⟨fun ok => ⟨rfl,ok⟩,And.right⟩

def rejection (rx : Literal) : Plan Unit :=
  (expectTrue (StringFlags.permits rx.body)).bind fun _ => expectTrue (!rx.valid)

theorem rejection_iff {rx r t} : Flow.Runs machine (rejection rx) r () t ↔
    StringFlags.permits rx.body = true ∧ ¬ Admissible rx.codes ∧ t = r := by
  rw [rejection,((Confirms.test _ _).conj (Confirms.test _ _)).run,
    Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨ok,no⟩,last⟩
    refine ⟨ok,?_,last⟩
    intro yes
    have both := (valid_iff rx).mpr ⟨ok,yes⟩
    rw [no] at both
    cases both
  rintro ⟨ok,no,last⟩
  refine ⟨⟨ok,?_⟩,last⟩
  cases hit : rx.valid with
  | false => rfl
  | true => exact False.elim (no ((valid_iff rx).mp hit).2)

end JsProof.Test262.RegexpFlagAccess.AccessFlow
