import Test262TargetSuperClass
import Test262ArgumentProbeSlots
import ObjectStringExotic
import Test262AsyncFromSyncSyntax

/-!
Strict and non-simple functions expose unmapped arguments. Prove the length, indexed Get and strict callee separately from each comparison's source array literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassCaptureArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)

open ArgumentProbes (activation arg localObject)
open Assign (indexKey lengthKey)

def OwnRead (vs : List V) (k : Key) (v : V) :=
  Get ArgumentProbes.invoke (activation true vs) arg k (.object arg) 1
    (.normal v,activation true vs)

theorem actual_length (vs : List V) : OwnRead vs lengthKey (num vs.length) :=
  ⟨_,.own (ArgumentProbes.activation_node ..) (ArgumentProbes.activation_length ..),.data⟩

theorem actual_descriptor (vs : List V) (fits : vs.length ≤ Arrays.maxLength)
    (i : Nat) (small : i < Arrays.maxLength) :
    (localObject true vs).own (indexKey i) =
      (Arguments.atIndex vs i).map Descriptor.fresh := by
  have ne : indexKey i ≠ ArgumentScripts.calleeKey := by
    intro eq
    have result := Arrays.indexKey_parses small
    rw [eq] at result
    cases result
  rw [localObject,ArgumentScripts.own_other ne (by intro no;cases no),
    Arguments.initial_index _ _ _ fits small]

theorem actual_index {vs : List V} {i : Nat} {v : V} (fits : vs.length ≤ Arrays.maxLength)
    (small : i < Arrays.maxLength) (hit : Arguments.atIndex vs i = some v) :
    OwnRead vs (indexKey i) v := by
  have got := actual_descriptor vs fits i small
  rw [hit] at got
  exact ⟨_,.own (ArgumentProbes.activation_node ..) got,.data⟩

def args : Option Text → List V
  | none => []
  | some s => [.primitive (.text s)]

def literal (input : Option Text) :=
  Arrays.build (some 0) (args input).length ((args input).map some)

def first (input : Option Text) (array : Object) :=
  array.own (indexKey 0) =
    (Arguments.atIndex (args input) 0).map Descriptor.fresh

theorem literal_layout (input : Option Text) :
    Arrays.lengthOf (literal input) = some ((args input).length,true) ∧
    first input (literal input) := by
  refine ⟨Arrays.build_length _ _ ?_,?_⟩
  · cases input
    · exact Nat.zero_le _
    · exact (by decide : 1 ≤ Arrays.maxLength)
  · cases input <;> rfl

def comparison (l r : Option Text) :=
  (args r).length = (args l).length ∧
    ∀ i, i < (args l).length →
      ∃ v, (literal l).own (indexKey i) = some (.fresh v) ∧ OwnRead (args r) (indexKey i) v

theorem compare_iff {l r} : comparison l r ↔ l = r := by
  constructor
  · rintro ⟨same,all⟩
    cases l with
    | none => cases r <;> cases same; rfl
    | some a =>
      cases r with
      | none => cases same
      | some b =>
        obtain ⟨v,own,read⟩ := all 0 (Nat.le_refl 1)
        have equal := Get.deterministic read (actual_index (vs := args (some b))
          (i := 0) (v := .primitive (.text b)) (by decide : 1 ≤ Arrays.maxLength) (by decide) rfl)
        cases equal
        cases own
        rfl
  · rintro rfl
    refine ⟨rfl,?_⟩
    intro i h
    cases l with
    | none => cases h
    | some s =>
      have zero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      subst i
      exact ⟨.primitive (.text s),rfl,actual_index (by decide : 1 ≤ Arrays.maxLength) (by decide) rfl⟩

def prototypeChain : Heap Unit :=
  ⟨[{}, {prototype := some 0},{prototype := some 1}],()⟩

/-- Only the named key is observed, so the transient string wrapper
uses the separate string-index test followed by ordinary lookup. -/
def Defaulted (s : Text) : Prop :=
  StringIndex.property s (key "test262") = none ∧
    Get FunctionNew.deny prototypeChain 2 (key "test262") (.primitive (.text s)) 3
      (.normal .undef,prototypeChain)

theorem defaulted (s : Text) : Defaulted s :=
  ⟨rfl,get_iff.mpr rfl⟩

end JsProof.Test262.ClassCaptureArgs
