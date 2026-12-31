import Test262FunctionRestNamesStringify

/-! After the left primitive conversion returned a string, addition appends the decimal rendering of the right primitive. Detect string overflow independently of any host representation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def output (xs : List Nat) (rhs : Nat) : Option Text := do
  let h ← init xs
  guard (path h)
  let (.normal s,_) ← join h (.object 2) | none
  let t ← render (.ofNat rhs)
  guard (decide (s.length + t.length ≤ 9007199254740991))
  return s ++ t

def Produces (xs : List Nat) (rhs : Nat) (v : Text) :=
  ∃ h u s t, Created xs h ∧ Converted h u s ∧ NumberText.render (.ofNat rhs) = some t ∧
    s.length + t.length ≤ 9007199254740991 ∧ v = s ++ t

theorem produced {xs rhs v} (ok : output xs rhs = some v) : Produces xs rhs v := by
  unfold output at ok
  obtain ⟨h,a,r⟩ := unpack ok
  obtain ⟨_,b,r⟩ := unpack r
  obtain ⟨⟨result,u⟩,c,r⟩ := unpack r
  cases result with
  | normal s =>
    obtain ⟨t,d,r⟩ := unpack r
    obtain ⟨_,e,r⟩ := unpack r
    cases r
    rw [rendered] at d
    exact ⟨h,u,s,t,created a,converted (GeneratorMeta.guarded b) c,d,of_decide_eq_true (GeneratorMeta.guarded e),rfl⟩
  | _ => cases r

end JsProof.Test262.FunctionRestNames
