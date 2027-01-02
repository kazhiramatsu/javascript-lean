import FlowClassRegExpBirthReserve

/-! The declaration precedes the initializer. A relational witness can
    leave unrelated slots unspecified. Replay it from the actual scope,
    preserving the parsed expression, allocation identity and whole heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBirth.BirthFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringFlags (Realm Scope)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpContext (Literal)
open StringScripts (World getter)
open StringScripts.StringFlow (Code fire fires)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpKind (initial)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def make (b : Binding) : Plan (Literal × ObjectId) :=
  (createPlan b.source).bind fun result =>
    if result.2 ≠ globalId then (install b.name result.2).bind fun _ => .done result
    else .blocked "fresh id aliases global"

theorem make_iff {r b p i t} : Runs machine (make b) r (p,i) t ↔
    create r b = some ⟨p,i,t⟩ := by
  rw [make,Runs.bind_iff,create]
  constructor
  · rintro ⟨⟨q,j⟩,u,first,next⟩
    rw [create_iff.mp first]
    by_cases ne : j ≠ globalId
    · dsimp only at next
      rw [ite_eq_left ne] at next
      obtain ⟨_,_,second,last⟩ := Runs.bind_iff.mp next
      cases last
      obtain ⟨eq,put⟩ := installed.mp second
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ite_eq_left ne,put]
      change some (Frame.mk _ _ ⟨_,u.scope⟩) = _
      rw [eq]
    · dsimp only at next
      rw [ite_eq_right ne] at next
      cases next
  intro hit
  obtain ⟨⟨q,j,u⟩,made,finish⟩ := Assign.bind_some_iff.mp hit
  dsimp only at finish
  by_cases ne : j ≠ globalId
  · rw [ite_eq_left ne] at finish
    obtain ⟨w,put,ok⟩ := Assign.bind_some_iff.mp finish
    cases ok
    refine ⟨_,_,create_iff.mpr made,?_⟩
    dsimp only
    rw [ite_eq_left ne]
    exact .bind ((installed (t := ⟨w,u.scope⟩)).mpr ⟨rfl,put⟩) .done
  · rw [ite_eq_right ne] at finish; cases finish

def replay (σ : Scope) (b : Binding) (v : Frame) : Realm :=
  ⟨v.realm.heap,scopeAfter σ v.id b.source.x.code⟩

theorem rebuild (made : Created r b v) (σ : Scope) :
    Runs machine (make b) {r with scope := σ} (v.parsed,v.id) (replay σ b v) := by
  obtain ⟨u,hit,_,placed⟩ := made.evaluation
  have put := (Flow.ScriptCell.installed fires).mp
    ((Flow.ScriptCell.placed fires false).mpr (placed false))
  rw [make_iff,create,reconstruct hit σ]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left made.distinct,put]
  rfl

end JsProof.Test262.RegExpBirth.BirthFlow
