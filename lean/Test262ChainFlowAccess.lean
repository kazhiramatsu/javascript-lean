import Test262ChainFlowRun
import Test262ValueChoice
import Test262OptionalLex
import Test262NumberText
import ObjectRules
import Test262Reflexivity

/-!
Data-only reference resolution is justified for every getter interpretation on the same heap. The stored raw key is converted once, and the ordinary Get/Set correspondence exposes the actual receiver and descriptor search.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainFlow
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

def keyOf : V → Option Key
  | .primitive .undef => some (key "undefined")
  | .primitive .null => some (key "null")
  | .primitive (.flag b) => some (key (if b then "true" else "false"))
  | .primitive (.text s) => some (.string s)
  | .primitive (.number n) => do pure (.string (← NumberText.render n))
  | .symbol id => some (.symbol id)
  | _ => none

theorem zero_keys :
    keyOf (.primitive (.number .negZero)) = keyOf (num 0) ∧
    keyOf (num 0) = some (Objects.Assign.indexKey 0) := by
  constructor <;> kernel_rfl

variable {S : Type}

/-- Closed data-only fragment. Refuse accessors instead of guessing their
result. A missing property still requires a complete prototype search. -/
def data (h : Heap S) (base raw _receiver : V) : Option (Outcome S V) :=
  match base with
  | .object i => do
    let k ← keyOf raw
    match ← Objects.search h i k h.nodes.length with
    | none => pure (.normal .undef,h)
    | some ⟨_,.data v ..⟩ => pure (.normal v,h)
    | _ => none
  | .primitive .undef | .primitive .null => some (.typeError,h)
  | _ => none

theorem data_get {h : Heap S} {i raw receiver out}
    (ran : data h (.object i) raw receiver = some out) :
    ∃ k v, keyOf raw = some k ∧ out = (Objects.Completion.normal v,h) ∧
      ∀ calls, Objects.Get calls h i k receiver h.nodes.length (.normal v,h) := by
  rw [data] at ran
  obtain ⟨k,converted,ran⟩ := unpack ran
  obtain ⟨hit,found,ran⟩ := unpack ran
  cases hit with
  | none =>
    cases ran
    refine ⟨k,_,converted,rfl,fun calls => Objects.get_iff.mpr ?_⟩
    rw [Objects.get,found]; rfl
  | some field =>
    obtain ⟨_,d⟩ := field
    cases d <;> try cases ran; done
    cases ran
    refine ⟨k,_,converted,rfl,fun calls => Objects.get_iff.mpr ?_⟩
    rw [Objects.get,found]; rfl

theorem read_optional {h : Heap S} {i raw v}
    (ran : data h (.object i) raw (.object i) = some (.normal v,h)) :
    ∃ k, keyOf raw = some k ∧ ∀ calls,
      Optional.field calls h (.object i) k h.nodes.length = some (.normal v,h) := by
  obtain ⟨k,_,converted,eq,rule⟩ := data_get ran
  cases eq
  exact ⟨k,converted,fun calls => Objects.get_iff.mp (rule calls)⟩

/-- A fresh string-key assignment on an ordinary object requires a
verified absence all the way to a null prototype. No setter can run. -/
def writeNew (h : Heap S) (i : ObjectId) (raw v : V) : Option (Heap S) := do
  let k ← keyOf raw
  let .none ← Objects.search h i k h.nodes.length | none
  let (.normal true,t) ← Objects.set (fun _ _ _ _ => (.typeError,h))
    h i k v (.object i) h.nodes.length | none
  pure t

theorem assigned {h t : Heap S} {i raw v} (ok : writeNew h i raw v = some t) :
    ∃ k, keyOf raw = some k ∧ Objects.Search h i k h.nodes.length none ∧
      ∀ calls, Objects.Set calls h i k v (.object i) h.nodes.length (.normal true,t) := by
  obtain ⟨k,converted,ok⟩ := unpack ok
  obtain ⟨hit,search,ok⟩ := unpack ok
  cases hit with
  | some _ => cases ok
  | none =>
    obtain ⟨⟨result,u⟩,write,ok⟩ := unpack ok
    cases result with
    | typeError | throwValue _ => cases ok
    | normal b =>
      cases b <;> cases ok
      refine ⟨k,converted,Objects.search_iff.mpr search,fun calls => Objects.set_iff.mpr ?_⟩
      rw [Objects.set,search] at write ⊢
      exact write

end JsProof.Test262.ChainFlow
