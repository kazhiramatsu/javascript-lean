import Test262SmStrictShrinkExecute

/-!
Use the actual assert.throws catch projection and its constructor identity test. A successful compareArray includes an ordinary read of the escaped receiver, both length reads and every pair of indexed Gets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictShrink
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictArray (Seed Cells)
open TryCatch (World calls fetch property)
open Objects.Arrays

def throwType : TryCatch.Action := fun s => do
  let (error,t) ← HarnessSelf.make s (.object 14) []
  pure (.thrown error,t)

def handler := TryCatch.catchAs "thrown" (HarnessSelf.catches false (.object 14) [])

def catches (h : World) : Option World := do
  let f ← fetch false "TypeError" h
  guard (decide (f = .object 14))
  let (.returned v,t) ← TryFlow.run .undef throwType (some handler) none h | none
  guard (decide (v = .undef))
  pure t

def Caught (h t : World) :=
  fetch false "TypeError" h = some (.object 14) ∧
  TryFlow.Execution .undef throwType (some handler) none h (.returned .undef,t)

theorem caught {h t} (ok : catches h = some t) : Caught h t := by
  obtain ⟨v,ctor,passed⟩ := unpack ok
  obtain ⟨_,expected,passed⟩ := unpack passed
  obtain ⟨⟨c,u⟩,done,accept⟩ := unpack passed
  cases c with
  | returned x =>
    obtain ⟨_,yes,finish⟩ := unpack accept
    cases finish
    rw [of_decide_eq_true (guarded yes)] at done
    exact ⟨ctor.trans (congrArg some (of_decide_eq_true (guarded expected))),TryFlow.run_iff.mp done⟩
  | _ => cases accept

-- Arrays have data lengths and the projected prototype adds no indices.
def inspect (id : Nat) (xs : Cells) (w : World) : Option World := do
  let v ← HarnessArray.read w out field
  guard (decide (v = .object id))
  let (expected,h) ← HarnessArray.literal w (xs.map (Option.map num))
  let .true ← HarnessArray.check h ⟨id,xs.length⟩ expected | none
  pure h

def Compared (id : Nat) (xs : Cells) (w t : World) :=
  Get calls w out field (.object out) w.nodes.length (.normal (.object id),w) ∧
    ∃ expected, HarnessArray.literal w (xs.map (Option.map num)) = some (expected,t) ∧
      HarnessArray.Compared t ⟨id,xs.length⟩ expected true ∧
      ∀ j, j < xs.length → HarnessArray.sameAt t ⟨id,xs.length⟩ expected j

theorem compared {id xs w t} (ok : inspect id xs w = some t) : Compared id xs w t := by
  obtain ⟨v,read,ok⟩ := unpack ok
  have val := HarnessArray.read_get read
  obtain ⟨_,same,ok⟩ := unpack ok
  obtain ⟨⟨expected,h⟩,fresh,ok⟩ := unpack ok
  obtain ⟨pass,cells,done⟩ := unpack ok
  cases pass with
  | false => cases done
  | true =>
    cases done
    rw [of_decide_eq_true (guarded same)] at val
    exact ⟨get_iff.mpr val,expected,fresh,HarnessArray.compared cells,(HarnessArray.covers cells).2⟩

end JsProof.Test262.SmStrictShrink
