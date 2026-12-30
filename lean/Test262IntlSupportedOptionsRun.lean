import Test262IntlSupportedOptionsValues
import Test262IntlSupportedOptionsRead
import Test262IntlSupportedDefaultReceiver

/-!
Project each callback onto the one live option and request. Other
option values and callback results do not escape this source fragment.
The dense forEach proofs preserve indices and values in both loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedOptions
open Values Objects


open Intl.Options (each Each every)
open Intl.Options.Choice (Input)
open Intl.Locales (text)
open IntlSupportedDefault (receiver Receiver)

def rows (p : Program) : List Objects.Value :=
  [.undef,text p.first,text p.second,.object 1]

def asInput (result : Text) : Objects.Value → Input
  | .primitive (.text s) => .string s
  | .object 1 => .method result
  | _ => .missing

def good (result : Text) (v : Objects.Value) :=
  let input := asInput result v
  decide (v = input.value) && positive input

def Accepted (result : Text) (v : Objects.Value) :=
  v = (asInput result v).value ∧ Allowed (asInput result v)

theorem accepted (result : Text) : ∀ v, good result v = true → Accepted result v := by
  intro v ok
  unfold good at ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,allowed ok.2⟩

def verify (p : Program) :=
  every (rows p) (good p.result) && every p.invalid negative

structure Passed (p : Program) : Prop where
  services : IntlSupportedLists.Helper
  brand : ∀ s ∈ IntlConstruction.roster, ∀ d, Receiver s d
  valid : Each (rows p) (good p.result) (Accepted p.result)
  invalid : Each p.invalid negative Denied

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  exact ⟨IntlSupportedLists.helper,receiver,each ok.1 (accepted _),each ok.2 denied⟩
end JsProof.Test262.IntlSupportedOptions
