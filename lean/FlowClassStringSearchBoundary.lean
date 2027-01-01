import FlowClassStringSearchFile

/-! An even sum just beyond 2^53 is exactly representable. The two
    domains thus differ on a well-formed, parsed script. No conclusion
    about the bounded checker is inferred from Verified alone. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringSearch.SearchFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World Argument Statement initial)
open StringScripts.StringFlow (Code plain plain_models)

def boundarySource := "const x = 'ab'; assert('a'.endsWith('a', x.length + 9007199254740992));"
def boundaryTokens := (DataViewNumericScan.first boundarySource).getD []
def boundaryCall : LengthCall :=
  ⟨"endsWith",text [97],text [97],"x",2^53,.flag true⟩
def boundaryBinding : Statement := .bind "x" false (text [97,98])
def boundary : Program := [.plain boundaryBinding,.length boundaryCall]
def boundaryHeap : World :=
  {initial with extra.locals := [⟨"x",.primitive (.text [97,98]),false⟩]}

set_option maxHeartbeats 600000 in
theorem boundary_read :
    DataViewNumericScan.lexCut boundarySource "" boundarySource = .ok boundaryTokens ∧
    parse boundaryTokens = some boundary := ⟨rfl,rfl⟩

theorem boundary_run : Runs initial boundary boundaryHeap := by
  refine .cons .plain trivial (StringScripts.step_sound (t := boundaryHeap) rfl) ?_
  have expanded : Expands boundaryHeap (.length boundaryCall)
      (boundaryCall.apply 9007199254740994) := precise_iff.mp rfl
  exact .cons expanded (admitted rfl) (StringScripts.step_sound (t := boundaryHeap) rfl) .nil

theorem boundary_separates :
    Complete .precise boundary ∧ Verified boundary ∧
    check boundary = false ∧ ¬Complete .bounded boundary := by
  have ok : Complete .precise boundary :=
    ⟨rfl,_,precise_trace_iff.mpr boundary_run⟩
  have no : check boundary = false := rfl
  exact ⟨ok,complete_iff.mp ok,no,fun ran => by
    have yes := check_iff.mp ran
    rw [no] at yes
    cases yes⟩

theorem boundary_pass (strict : Bool) :
    Pass strict (script strict boundarySource) ∧
    StringSearch.Pass strict (script strict boundarySource) := by
  have yes : Pass strict (script strict boundarySource) :=
    ⟨boundarySource,"",boundaryTokens,boundary,lexedWith _ (header := "") rfl rfl
      boundary_read.1 strict,boundary_read.2,boundary_separates.1⟩
  exact ⟨yes,pass_iff.mp yes⟩

end JsProof.Test262.StringSearch.SearchFlow
