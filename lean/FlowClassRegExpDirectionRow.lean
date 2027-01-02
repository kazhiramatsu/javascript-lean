import FlowClassRegExpDirectionReplay
import FlowClassRegExpGroupCheck
import Test262RegExpDirectional

/-! Compare a returned array against a fresh literal or test null.
    A comparison never runs if dispatch fails. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectional.DirectionFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPattern (initial)

open RegExpGroupView.ArrayFlow (compareArray compared_iff exact_compare)

def inspectPlan (extra : List Object) : V → Expected → Code Unit
  | .primitive .null,.null => .done ()
  | .object i,.array xs => compareArray extra i xs
  | _,_ => .blocked "result kind"

theorem inspect_iff {h v e t} :
    (∃ extra, Runs machine (inspectPlan extra v e) h () t) ↔ Observed h v e t := by
  constructor
  · rintro ⟨extra,hit⟩
    rcases v with (_|_|_|_|_|_)|i|_ <;> cases e <;> try cases hit
    · exact .null
    · exact .array (compared_iff.mp ⟨extra,hit⟩)
  intro seen
  cases seen with
  | null => exact ⟨[],.done⟩
  | array proof => exact compared_iff.mpr proof

theorem inspect_exact {h v e t} :
    Runs machine (inspectPlan [] v e) h () t ↔ inspect h v e = some t := by
  rcases v with (_|_|_|_|_|_)|i|_ <;> cases e <;>
    try exact exact_compare
  all_goals rw [Flow.Linear.runs_iff]
  all_goals constructor <;> intro hit <;> cases hit <;> rfl

def row (extra : List Object) (r : Row) : Code Unit :=
  (expectTrue (Strings.allowed r.input)).bind fun _ =>
    (send r.pattern r.input r.method).bind fun v => inspectPlan extra v r.expected

theorem row_iff {r t} :
    (∃ extra, Runs machine (row extra r) initial () t) ↔ Ran r t := by
  constructor
  · rintro ⟨extra,hit⟩
    obtain ⟨_,u,yes,next⟩ := Runs.bind_iff.mp hit
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp yes
    obtain ⟨v,h,ran,seen⟩ := Runs.bind_iff.mp next
    exact ⟨Strings.allowed_iff.mp ok,v,h,send_iff.mp ran,inspect_iff.mp ⟨extra,seen⟩⟩
  rintro ⟨ok,v,h,ran,seen⟩
  obtain ⟨extra,got⟩ := inspect_iff.mpr seen
  exact ⟨extra,.bind ((Confirms.test ..).run.mpr ⟨Strings.allowed_iff.mpr ok,rfl⟩)
    (.bind (send_iff.mpr ran) got)⟩

theorem row_exact {r t} : Runs machine (row [] r) initial () t ↔ run r = some t := by
  rw [row,Runs.bind_iff,run]
  constructor
  · rintro ⟨_,u,yes,next⟩
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp yes
    obtain ⟨v,h,ran,seen⟩ := Runs.bind_iff.mp next
    rw [ok]
    exact Assign.bind_some_iff.mpr ⟨(),rfl,Assign.bind_some_iff.mpr
      ⟨(v,h),exact_send.mpr (send_iff.mp ran),inspect_exact.mp seen⟩⟩
  intro hit
  obtain ⟨_,yes,next⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨v,h⟩,ran,seen⟩ := Assign.bind_some_iff.mp next
  exact ⟨(),initial,(Confirms.test ..).run.mpr ⟨GeneratorMeta.guarded yes,rfl⟩,
    .bind (send_iff.mpr (exact_send.mp ran)) (inspect_exact.mpr seen)⟩

end JsProof.Test262.RegExpDirectional.DirectionFlow
