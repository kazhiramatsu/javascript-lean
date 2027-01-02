import FlowClassicForTrapRun
import Test262ClassicForTrap

/-!
Reconstruct every reported field from the loop and its catch handler.
The check additionally fixes the exact phase and count at source level.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForTrapComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff Answer finishAt continue_iff)
open ClassicForTrap (Setup Work Slots nextCount setBody)
open ForOf (Fault Exit Scalar)
open Values (Text)
variable {c : ClassicForTrap.Code} {n : Nat} {r : ClassicFor.Final World}
open ClassicForTrap (Guard catchValue)
variable {p : ClassicForTrap.Program} {s t : World} {x : Scalar} {slots : Slots}


open ClassicForLabel (lex)
open ClassicForTrap (parse check)
variable {strict : Bool} {src : String}

def ResultAt (p : ClassicForTrap.Program) :=
  Trace (run p p.code.cost) {} (p.code.stage,p.code.reason,p.code.store) p.code.result.state

theorem result_iff : ResultAt p ↔ ClassicForTrap.ResultAt p := by
  rw [ResultAt,run_iff]
  constructor
  · rintro ⟨r,front,phase,thrown,value,cells,_⟩
    exact ⟨r,(execution_iff (models _)).mp front,phase,thrown,value,cells⟩
  · rintro ⟨r,front,phase,thrown,value,cells⟩
    exact ⟨r,(execution_iff (models _)).mpr front,phase,thrown,value,cells,
      congrArg ClassicFor.Final.state (ClassicForTrap.characterize.mp front).2⟩

theorem check_iff : check p = true ↔ ResultAt p :=
  ClassicForTrap.result_iff.trans result_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ ResultAt p

theorem pass_iff : Pass strict src ↔ ClassicForTrap.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl result_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true ∧ Observed p := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := h
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result,_,_,_,result⟩

end JsProof.Test262.ClassicForTrapComposition
