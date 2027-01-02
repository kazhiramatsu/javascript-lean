import FlowClassRegExpMatchWorld

/-! The ordinary matcher path has no custom constructor implementation.
    Run the method lookup, species construction and compilation checks separately. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchIterator.MatchFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate isolate_eq)
open Flow.Linear.Commands (receipt)
open RegExpMatch (Literal Site)
open RegExpMatch.SpeciesFlow (set set_effect lookup reserve flags define_flags)
open RegExpMatchInput (Change resultText nullish change argument setup Prepared)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpSteps.StepFlow (Schedule comparePlan Sequence)
open StringScripts (State World proto)
open StringScripts.StringFlow (Code V allocate)
open SpeciesConstructor (ctorKey)
open StringFlags (Realm)
open Values (Text)
variable {h t : World} {x : Row} {s : Site Unit} {a : V} {l : Literal} {op : Change}

open RegExpMatch.SpeciesFlow (execute execute_iff Handler Handles)
open RegExpMatchAll (Result)
open Flow.Linear (fetch expectTrue Confirms)

def noOverride : Handler Unit := fun _ _ _ => .blocked "no replacement constructor"

theorem missing : Handles noOverride absent := fun _ _ _ => Flow.Effect.Implements.blocked _

theorem site_iff {out} : s.Executed absent a out ↔ s.execute absent a = some out := by
  refine ⟨?_,Site.executed⟩
  rintro ⟨path,ran⟩
  rw [Site.execute,ite_eq_left (RegExpMatch.AccessFlow.resolves.mpr path)]
  exact RegExpMatchAll.run_iff.mpr ran

def invoke (s : Site Unit) (a : V) : Code RegExpMatchAll.Result :=
  (execute s noOverride absent a).bind fun
  | .normal q => fetch (RegExpSteps.compile q.matcher) fun _ => .done q
  | _ => .blocked "normal iterator result expected"

theorem invoke_iff {q} :
    Runs machine (invoke s a) s.realm.heap q t ↔
      s.Executed absent a (.normal q,t) ∧ ∃ code, RegExpSteps.compile q.matcher = some code := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,call,tail⟩
    cases out with
    | typeError | throwValue => cases tail
    | normal r =>
      rw [Flow.Linear.runs_iff,Flow.Linear.lookup] at tail
      cases compiled : RegExpSteps.compile r.matcher with
      | none => rw [compiled] at tail;cases tail
      | some code =>
        rw [compiled] at tail
        cases tail
        exact ⟨(execute_iff missing).mp call,code,compiled⟩
  rintro ⟨seen,code,compiled⟩
  refine ⟨.normal _,_,(execute_iff missing).mpr seen,?_⟩
  rw [Flow.Linear.runs_iff,Flow.Linear.lookup,compiled]
  rfl

end JsProof.Test262.RegExpMatchIterator.MatchFlow
