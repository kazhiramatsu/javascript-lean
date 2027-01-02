import JModelNumberStatement
import FlowSeries

/-!
Split the trace at any assertion, including after an explicit throw.
The final heap of the method call is the initial heap of the suffix.
The string property applies to the actual receiver and conversion state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberMethod
open Test262 Test262.NumberFormat Values
open ObjectBox (World State Brand put)
open GeneratorMeta (V key flag num)
open AssignmentProperty (Layout)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching insisting require require_iff)
variable {h t u z : World} {self param : V} {x : Option Number} {m : Method}
  {out : Reply} {converted : ConvertedValue} {arg : Argument} {req : Request}
  {cls : Option Layout} {cmd : NumberFormat.Command} {xs ys cs : List NumberFormat.Command}
abbrev sequence (cls : Option Layout) := Flow.Series.compile (statement cls)

theorem sequence_iff : Runs machine (sequence cls cs) h () t ↔ Steps cls h cs t := by
  induction cs generalizing h with
  | nil =>
    rw [sequence,Flow.Series.empty]
    exact ⟨fun e => by cases e; exact .nil,fun r => by cases r; rfl⟩
  | cons c cs ih =>
    rw [sequence,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,rest⟩
      exact .next (step_iff.mp one) (ih.mp rest)
    · intro ok
      cases ok with
      | next one more => exact ⟨_,step_iff.mpr one,ih.mpr more⟩

theorem split :
    Steps cls h (xs ++ ys) t ↔ ∃ mid, Steps cls h xs mid ∧ Steps cls mid ys t := by
  rw [← sequence_iff,sequence,Flow.Series.append]
  exact exists_congr fun _ => and_congr sequence_iff sequence_iff

theorem assertion {check : NumberFormat.Check} :
    Runs machine (sequence cls (xs ++ .test req check :: ys)) h () t ↔
      ∃ before after out, Steps cls h xs before ∧ Runs machine (perform hooks req) before out after ∧
        Meets check out ∧ Steps cls after ys t := by
  rw [sequence,Flow.Series.append]
  constructor
  · rintro ⟨_,first,rest⟩
    obtain ⟨_,one,more⟩ := Flow.Series.cons.mp rest
    obtain ⟨_,ran,ok⟩ := step_iff.mp one
    exact ⟨_,_,_,sequence_iff.mp first,(perform_iff hooks_ok).mpr ran,ok,sequence_iff.mp more⟩
  · rintro ⟨_,_,_,first,ran,ok,more⟩
    exact ⟨_,sequence_iff.mpr first,Flow.Series.cons.mpr
      ⟨_,step_iff.mpr ⟨_,(perform_iff hooks_ok).mp ran,ok⟩,sequence_iff.mpr more⟩⟩

theorem caught :
    Runs machine (sequence cls (xs ++ .test req .caught :: ys)) h () t ↔
      ∃ before after, Steps cls h xs before ∧
        Runs machine (perform hooks req) before (.error .rangeError) after ∧
        Steps cls after ys t := by
  rw [assertion]
  constructor
  · rintro ⟨b,a,r,first,ran,seen,last⟩
    cases r with
    | ok => cases seen
    | error => cases seen; exact ⟨b,a,first,ran,last⟩
  · rintro ⟨b,a,first,ran,last⟩
    exact ⟨b,a,_,first,ran,rfl,last⟩

theorem spelled {s : Values.Text}
    (run : Runs machine (sequence cls (xs ++ .test req (.text s) :: ys)) h () t) :
    ∃ b a self u v w n k arg, Steps cls h xs b ∧ Resolved b req self u ∧
      Evaluated u v w req.arg ∧ ThisNumber w self n ∧ Prepared w (some n) v arg a ∧
      Planned req.method (some n) arg (.ok k) ∧ k.Valid ∧ Spells k s n ∧ Steps cls a ys t := by
  obtain ⟨_,_,r,first,ran,seen,last⟩ := assertion.mp run
  cases r with
  | error => cases seen
  | ok =>
    cases seen
    obtain ⟨_,_,_,_,_,_,_,got,ev,valid,ready,planned,mode,text⟩ := returned ran
    exact ⟨_,_,_,_,_,_,_,_,_,first,got,ev,valid,ready,planned,mode,text,last⟩

end JsProof.JSCert.Registered.NumberMethod
