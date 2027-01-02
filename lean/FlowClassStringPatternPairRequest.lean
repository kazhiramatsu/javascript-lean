import FlowClassStringPatternPairClosure

/-! Resolve the primitive receiver's method before evaluating the
    argument. Record the exact post-argument state separately from
    what the older immediate-function observation guarantees. -/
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

open StringPattern.PatternFlow (select selected_iff fallbackPlan fallback_iff lookup_exact fallback_exact)

def request (site : Site) (m : StringPattern.Method) (v : V) (a : Argument) : Code V :=
  (select m v).bind fun _ =>
    (argument site a).bind fun d => require (fallbackPlan m v d)

theorem request_iff {m v a h x t} :
    (∃ site, Flow.Runs machine (request site m v a) h x t) ↔
      ∃ u d b, StringPattern.Selected m h v u ∧ Evaluated u a d b ∧
        StringPattern.Fallback m b v d (.normal x,t) := by
  constructor
  · rintro ⟨site,run⟩
    obtain ⟨_,u,hit,tail⟩ := Flow.Runs.bind_iff.mp run
    obtain ⟨d,b,got,call⟩ := Flow.Runs.bind_iff.mp tail
    exact ⟨u,d,b,selected_iff.mp hit,arguments.mp ⟨site,got⟩,
      fallback_iff.mp (require_iff.mp call)⟩
  rintro ⟨u,d,b,read,got,call⟩
  obtain ⟨site,ran⟩ := arguments.mpr got
  exact ⟨site,.bind (selected_iff.mpr read)
    (.bind ran (require_iff.mpr (fallback_iff.mpr call)))⟩

theorem request_exact {m v a h x t} :
    Flow.Runs machine (request .allocate m v a) h x t ↔
      ∃ u, m.lookup h v = some (.normal (.object m.owner),u) ∧
        StringPattern.fallback m (evaluate u a).2 v (evaluate u a).1 = some (.normal x,t) := by
  rw [request,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,hit,tail⟩
    obtain ⟨d,b,got,call⟩ := Flow.Runs.bind_iff.mp tail
    refine ⟨u,lookup_exact.mpr (selected_iff.mp hit),?_⟩
    rw [actual.mp got]
    exact fallback_exact.mpr (fallback_iff.mp (require_iff.mp call))
  rintro ⟨u,read,call⟩
  exact ⟨(),u,selected_iff.mpr (lookup_exact.mp read),
    .bind (actual.mpr rfl) (require_iff.mpr (fallback_iff.mpr (fallback_exact.mp call)))⟩

def asObject (read : Code V) : Code ObjectId :=
  read.bind fun
  | .object i => .done i
  | _ => .blocked "match returned no array"

theorem asObject_iff {read h i t} :
    Flow.Runs machine (asObject read) h i t ↔ Flow.Runs machine read h (.object i) t := by
  rw [asObject,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨(_|j|_),u,ran,done⟩ <;> cases done
    exact ran
  intro ran
  exact ⟨_,_,ran,.done⟩

def left (site : Site) (v : V) (a : Argument) :=
  asObject (request site .matching v a)

theorem left_iff {v a h i t} :
    (∃ site, Flow.Runs machine (left site v a) h i t) ↔ Matched h v a i t := by
  constructor
  · rintro ⟨site,ran⟩
    exact request_iff.mp ⟨site,asObject_iff.mp ran⟩
  intro found
  obtain ⟨site,ran⟩ := request_iff.mpr found
  exact ⟨site,asObject_iff.mpr ran⟩

theorem left_exact {v a h i t} :
    Flow.Runs machine (left .allocate v a) h i t ↔ matched h v a = some (i,t) := by
  rw [left,asObject_iff,request_exact]
  constructor
  · rintro ⟨u,hit,call⟩
    rw [matched,hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [call,decide_eq_true rfl]
    rfl
  intro ok
  obtain ⟨⟨c,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal x =>
    cases x with
    | object k =>
      obtain ⟨_,id,next⟩ := Assign.bind_some_iff.mp rest
      have eq : k = StringPattern.Method.matching.owner :=
        of_decide_eq_true (GeneratorMeta.guarded id)
      subst k
      obtain ⟨⟨z,b⟩,ran,done⟩ := Assign.bind_some_iff.mp next
      cases z with
      | normal w =>
        cases w <;> cases done
        exact ⟨u,read,ran⟩
      | _ => cases done
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.StringPatternPair.PairFlow
