import FlowLinearIsolate
import Test262ScopeEvalInstantiation

/-!
Search the declarative interval up to the variable environment. Strict eval
installs its own record. A sloppy search consumes only the non-conflicting
prefix, leaving the first conflicting frame at the head of the cursor.
The caller retains the whole original environment through a local cursor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalInterval
open Flow.Linear
open ScopeEval (Interval Place Instantiated instantiate)
variable {strict : Bool} {x : String} {frames : Interval} {q : Place}


def search (x : String) : Interval → Code Interval Place
  | [] => .done .caller
  | frame :: outer =>
    if Defaults.Read.present x frame then .done .syntaxError
    else .write outer (search x outer)

def suffixAt (x : String) : Interval → Interval
  | [] => []
  | frame :: outer =>
    if Defaults.Read.present x frame then frame :: outer else suffixAt x outer

theorem search_eq (x : String) (frames : Interval) :
    effect (search x frames) frames =
      some (instantiate false frames x,suffixAt x frames) := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    unfold instantiate at ih ⊢
    rw [search,suffixAt,ScopeEval.clashes]
    cases Defaults.Read.present x frame
    · exact ih
    · rfl

theorem stopped {frame rest} (hit : suffixAt x frames = frame :: rest) :
    x ∈ frame ∧ ∃ walked, frames = walked ++ frame :: rest ∧
      ScopeEval.clashes x walked = false := by
  induction frames with
  | nil => cases hit
  | cons hd tail ih =>
    rw [suffixAt] at hit
    cases h : Defaults.Read.present x hd with
    | true =>
      rw [ite_eq_left h] at hit
      cases hit
      exact ⟨Defaults.Read.present_iff.mp h,[],rfl,rfl⟩
    | false =>
      rw [ite_eq_right (by rw [h]; decide)] at hit
      obtain ⟨present,walked,rfl,no⟩ := ih hit
      exact ⟨present,hd :: walked,rfl,by rw [ScopeEval.clashes,h,no]; rfl⟩

def route {W : Type} (strict : Bool) (frames : Interval) (x : String) : Code W Place :=
  if strict then .done .isolated
  else (isolate frames (search x frames)).bind fun result => .done result.1

theorem route_eq {W : Type} (strict : Bool) (frames : Interval) (x : String) (s : W) :
    effect (route strict frames x) s = some (instantiate strict frames x,s) := by
  cases strict
  · unfold route
    rw [ite_eq_right (by decide)]
    rw [sequence,isolate_eq,search_eq]; rfl
  · rfl

theorem exact_place {W : Type} {s t : W} :
    Flow.VM.Trace expansion (Flow.VM.start (route strict frames x) s)
        (Flow.VM.start (.done q) t) ↔ Instantiated strict frames x q ∧ s = t := by
  rw [trace_iff,route_eq,Option.some.injEq,Prod.mk.injEq]
  apply and_congr _ Iff.rfl
  constructor
  · rintro rfl; exact ScopeEval.instantiated _ _ _
  · intro h
    cases h with
    | isolated => rfl
    | caller no =>
      unfold instantiate
      exact ite_eq_right (fun h => no (ScopeEval.clash_iff.mp h))
    | syntaxError hit =>
      unfold instantiate
      exact ite_eq_left (ScopeEval.clash_iff.mpr hit)

end JsProof.Test262.EvalInterval
