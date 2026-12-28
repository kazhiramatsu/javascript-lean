import Test262ResourceEffectStep

/-! Connect the script, helper profile and every trace step to the concrete source. Reaching the resource bound or encountering a missing operation cannot produce evidence. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

def evaluate (p : Program) : Option Frame := do
  let s ← initial p
  run p.ops s

def verify (wait deep : Bool) (p : Program) :=
  decide (wait = p.awaited ∧ deep = p.deep) && (evaluate p).isSome

def Verified (wait deep : Bool) (p : Program) : Prop :=
  wait = p.awaited ∧ deep = p.deep ∧
    ∃ s t, initial p = some s ∧ run p.ops s = some t ∧ Trace p.ops s t

theorem verified {wait deep p} : verify wait deep p = true ↔ Verified wait deep p := by
  constructor
  · intro ok
    obtain ⟨inputs,done⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨w,d⟩ := of_decide_eq_true inputs
    cases out : evaluate p with
    | none => rw [out] at done; cases done
    | some t =>
      obtain ⟨s,init,run⟩ := Assign.bind_some_iff.mp out
      exact ⟨w,d,s,t,init,run,executed run⟩
  · rintro ⟨rfl,rfl,s,t,init,run,_⟩
    have eq : evaluate p = some t := by rw [evaluate,init]; exact run
    rw [verify,eq,decide_eq_true (And.intro rfl rfl)]
    rfl

def Accepted (wait deep strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ Verified wait deep p

theorem proved {src header body : String} {ts : Tokens} {p : Program} {wait deep}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (ok : verify wait deep p = true) (strict : Bool) : Accepted wait deep strict (script strict src) := by
  obtain ⟨_,_,_,valid⟩ := parsed syntaxOk
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,syntaxOk,valid,verified.mp ok⟩

def check := verify false false
def Pass := Accepted false false

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  proved (wait := false) (deep := false) bind comment tokens syntaxOk ok strict

end JsProof.Test262.ResourceEffect
