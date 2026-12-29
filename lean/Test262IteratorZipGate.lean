import Test262IteratorZipGateLoops
import Test262IteratorZipGateTrial
import Test262Reflexivity

/-!
Static, argument and helper-identity checks for Joint Iteration. Each
observed call has its own full source entry. Pristine built-ins and a
working Function constructor are assumed by the intrinsic harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto)
open IteratorDraft (base ctor arrayProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

def usesIntrinsic : Trial → Bool
  | .invoke _ _ .helper => true
  | _ => false

def verify (intrinsic : Bool) (p : Program) : Bool :=
  decide (p.trials.any usesIntrinsic = intrinsic) && p.trials.all (check p.keyed)

def Passed (intrinsic : Bool) (p : Program) : Prop :=
  p.trials.any usesIntrinsic = intrinsic ∧ static realm p.keyed = true ∧
    IteratorDraft.Installed (IteratorZip.method p.keyed) ∧
    ∀ trial ∈ p.trials, Observed p.keyed trial

theorem verified {intrinsic p} (ok : verify intrinsic p = true) : Passed intrinsic p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  obtain ⟨hit,resolved⟩ := installed p.keyed
  exact ⟨of_decide_eq_true ok.1,hit,resolved,fun x v => checked (ok.2 x v)⟩

def Pass (intrinsic strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed intrinsic p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {intrinsic : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify intrinsic p = true) (mode : Bool) : Pass intrinsic mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IteratorZipGate
