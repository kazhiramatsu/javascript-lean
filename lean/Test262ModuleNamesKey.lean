import Test262ModuleNamespaceKeys
import TestNegativeModuleGrammar
import Test262Reflexivity

/-!
ECMA-262 §§16.2.1 and 16.2.3. Public export names are well-formed UTF-16.
The binding name of a namespace in the internal table remains unobservable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNames
open ModuleLive

open Values
open Negative.ModuleErrors (WellFormed wellFormed wellFormed_sound Single)
open ModuleNamespace (units)

-- Pack each valid surrogate pair into a scalar for the host String.
-- Malformed inputs cannot pass the WellFormed check below.
def scalars : Text → List Char
  | [] => []
  | u :: rest =>
    if Single u then Char.ofNat u :: scalars rest
    else match rest with
      | [] => []
      | v :: tail => Char.ofNat (Text.pairPoint u v) :: scalars tail

-- Keep "default" recognizable to ResolveExport. Every other public
-- key is tagged, including the spelling of the private namespace key.
-- This profile never observes the ordering of the encoded keys.
def encode (text : Text) : String :=
  if text = units "default" then "default"
  else String.ofList ('#' :: scalars text)

def recover (name : String) : Option Text :=
  if name = namespaceKey then none
  else if name = "default" then some (units "default")
  else match units name with
    | 35 :: rest => some rest
    | _ => none

def key (text : Text) : Option String :=
  if wellFormed text = true ∧ recover (encode text) = some text
  then some (encode text) else none

theorem roundtrip {text k} (h : key text = some k) :
    WellFormed text ∧ k = encode text ∧ recover k = some text := by
  unfold key at h
  split at h
  · rename_i ok
    cases h
    exact ⟨wellFormed_sound ok.1,rfl,ok.2⟩
  · cases h

theorem distinct_namespace {text k} (h : key text = some k) : k ≠ namespaceKey := by
  have seen := (roundtrip h).2.2
  intro eq
  rw [eq,recover,ite_eq_left rfl] at seen
  cases seen

theorem faithful {left right x y} (a : key left = some x) (b : key right = some y) :
    x = y ↔ left = right := by
  constructor
  · intro eq
    have seen := (roundtrip a).2.2
    rw [eq,(roundtrip b).2.2] at seen
    exact (Option.some.inj seen).symm
  · intro eq
    rw [(roundtrip a).2.1,eq,(roundtrip b).2.1]

theorem default_iff {text name} (h : key text = some name) :
    name = "default" ↔ text = units "default" := by
  have deflt : key (units "default") = some "default" := by kernel_rfl
  exact faithful h deflt

end JsProof.Test262.ModuleNames
