import Test262ArgumentIsolationRead

/-! Ordered summary inputs are generated only by verified calls. The global freshness guard rejects accidental redeclarations, including a second var upper. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

def collect : Program → Option (List Summary)
  | [] => some []
  | d::ds => do return (← summarize d)::(← collect ds)

inductive Executed : Program → List Summary → Prop where
  | done : Executed [] []
  | more {d ds s ss} : Summarized d s → Executed ds ss → Executed (d::ds) (s::ss)

theorem collected {p ss} (ok : collect p = some ss) : Executed p ss := by
  induction p generalizing ss with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    rw [collect] at ok
    obtain ⟨_,h,r⟩ := unpack ok
    obtain ⟨_,e,r⟩ := unpack r
    cases r
    exact .more (summarized h) (ih e)

def check (p : Program) : Bool :=
  match collect p with
  | some ss => distinct ss
  | none => false

def Verified (p : Program) := ∃ ss, Executed p ss ∧ distinct ss = true

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases h : collect p with
  | none => rw [h] at ok;cases ok
  | some ss =>
    rw [h] at ok
    exact ⟨ss,collected h,ok⟩

end JsProof.Test262.ArgumentIsolation
