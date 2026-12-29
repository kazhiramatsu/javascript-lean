import Test262NumberBoxedArray
import Test262Reflexivity

/-!
The general converter constructs the array and runs ordinary conversion. A separately evaluated five-element case reuses the proof of the joined text to keep kernel replay small. Its expansion is justified by output_iff.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberBoxed
open JsProof.Values JsProof.Objects
open NumberHooks (V)

namespace Dense

def arguments := [2,4,8,16,32]
def built := Arrays.build (some 3) 5 ((entries arguments).map some)
def heap := created built
def spelling : Text := [50,44,52,44,56,44,49,54,44,51,50]

def Finished (ns : List Nat) (n : Number) :=
  ∃ o t, Made ns o ∧ Strings.Coerced (options ns.length) (created o) target .number
    codec.asNumber (.normal n,t)

def execute (ns : List Nat) : Option Number := do
  let o ← make ns
  let (.normal n,_) ← Strings.toNumber (options ns.length) (created o) target | none
  return n

theorem execute_iff : execute ns = some n ↔ Finished ns n := by
  constructor
  · intro ok
    obtain ⟨o,prepared,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨answer,t⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
    cases answer with
    | normal v =>
      cases eq
      exact ⟨o,t,made_iff.mp prepared,numbered ran⟩
    | _ => cases eq
  · rintro ⟨o,t,a,b⟩
    rw [execute,made_iff.mpr a]
    have run : Strings.toNumber (options ns.length) (created o) target = some (.normal n,t) :=
      Strings.coerce_iff.mpr b
    dsimp only [Bind.bind,Option.bind]
    rw [run]
    rfl

theorem prepared : make arguments = some built := rfl

theorem joined_text :
    ArrayJoin.invoke join heap target .undef 5 = some (.normal spelling,heap) := by kernel_rfl

theorem all_indices :
    ∃ cost, ArrayJoin.Executes join heap target .undef (.normal spelling,heap) cost ∧
      cost = 5 ∧ ArrayJoin.Picks join 6 heap 0 [[50],[52],[56],[49,54],[51,50]] heap := by
  obtain ⟨cost,exec,_⟩ := ArrayJoin.invoke_iff.mp joined_text
  obtain ⟨plan,h,_,a,_,_,count,_⟩ := ArrayJoin.normal_result exec
  have b : ArrayJoin.prepare join heap target .undef =
      some (.normal ⟨6,5,[44]⟩,heap) := rfl
  rw [b] at a
  cases a
  refine ⟨cost,exec,count,?_⟩
  apply ArrayJoin.Picks.more (u:=heap) rfl
  · kernel_rfl
  apply ArrayJoin.Picks.more (u:=heap) rfl
  · kernel_rfl
  apply ArrayJoin.Picks.more (u:=heap) rfl
  · kernel_rfl
  apply ArrayJoin.Picks.more (u:=heap) rfl
  · kernel_rfl
  apply ArrayJoin.Picks.more (u:=heap) rfl
  · kernel_rfl
  exact .done

theorem dispatched :
    ArrayJoin.stringify (dispatch 5) heap target = some (.normal (.primitive (.text spelling)),heap) := by
  kernel_rfl

theorem represented :
    ArrayJoin.Stringifies (dispatch 5) heap target (.normal (.primitive (.text spelling)),heap) ∧
      NumericText.Converts spelling .nan ∧ NumericText.parse (NumericText.trim spelling) = none :=
  ⟨ArrayJoin.stringify_iff.mp dispatched,(NumericText.toNumber_iff _ _).mp rfl,
   ((NumericText.invalid_iff _).mp rfl).2⟩

theorem vector : Finished arguments .nan := by
  refine ⟨built,heap,made_iff.mp prepared,.value (x:=.primitive (.text spelling)) ?_ rfl⟩
  apply Conversion.Exotic.run_iff.mp
  kernel_rfl

def output (ns : List Nat) := if ns = arguments then some Number.nan else execute ns

theorem output_iff : output ns = some n ↔ Finished ns n := by
  rw [output,← execute_iff]
  split
  · subst ns
    rw [execute_iff.mpr vector]
  · rfl

end Dense

end JsProof.Test262.NumberBoxed
