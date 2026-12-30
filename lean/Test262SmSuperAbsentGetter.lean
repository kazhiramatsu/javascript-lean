import Test262SmSuperAbsentCatch
import Test262SmTargetCallRounds
import Test262GeneratorMetaEval

/-!
The function declaration is installed before its textual position. Read the dense array and the getter once, including a real try/catch, a comparison to zero and the second length read after the increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAbsent
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

namespace Getter
def function (name : String) := (FunctionNew.ordinary start name 0).2
def prepared (name : String) := (function name).setNode 10
  ((receiver 0).put (key name) (.data (.object 12) true true false))
def accessor : Object := (receiver 0).put (key "try") (.accessor (some 14) none true true)
def tokens (name : String) := stack (prepared name) [accessor,fn 1 "get try" 0]
def entry := str "try"
def arr := (Arrays.literal (some 4) [some entry]).getD {}
def ready (name : String) := ((tokens name).allocate arr).2
def issueOnCall (field : Missing) (h : Store) :=
  call 13 (.object 13) field h

-- This fragment invokes only the object literal's getter. A missing
-- method in its try body is caught locally. Control falls off the end.
def calls (field : Missing) : Calls Unit := fun id recv args h =>
  if id = 14 ∧ recv = .object 13 ∧ args = [] then
    match issueOnCall field h with
    | some (.typeError,t) => (.normal .undef,after t)
    | _ => (.typeError,h)
  else (.typeError,h)

structure Body (field : Missing) (i : Nat) (h t : Store) : Prop where
  cursor : i = 0
  length : Get deny h 15 (key "length") (.object 15) 1 (.normal (num 1),h)
  indexed : Get deny h 15 (key "0") (.object 15) 1 (.normal entry,h)
  lookup : Lookup h 13 (.object 13) field.name
  failure : issueOnCall field h = some (.typeError,h)
  caught : Caught false h
  effect : t = after h
  called : calls field 14 (.object 13) [] h = (.normal .undef,t)
  observed : Get (calls field) h 13 (key "try") (.object 13) 1 (.normal .undef,t)
  compared : GeneratorMeta.strict .undef (num i) = false

structure Trace (name : String) (field : Missing) : Prop where
  created : (function name).node 12 = some (FunctionNew.ordinaryFunction name 0 11)
  hoisted : Finds (prepared name) 10 name 12 1
  installed : ClassDefinition.Defined ((((prepared name).allocate (receiver 0)).2.allocate
    (fn 1 "get try" 0)).2) 13 (key "try") (.accessor (some 14) none true true) (tokens name)
  array : SmSuperSpread.Allocated (tokens name) [entry] 15 (ready name)
  loop : SmTargetCall.Rounds 1 (Body field) 0 1 (ready name) (after (ready name))
  finalGuard : Get deny (after (ready name)) 15 (key "length") (.object 15) 1
    (.normal (num 1),after (ready name))

theorem traces (name : String) (field : Missing) : Trace name field := by
  have read : Lookup (ready name) 13 (.object 13) field.name :=
    missing (o:=accessor) _ _ rfl rfl rfl
  have miss : issueOnCall field (ready name) = some (.typeError,ready name) := read.failedCall ops
  have result : calls field 14 (.object 13) [] (ready name) = (.normal .undef,after (ready name)) := by
    rw [calls,ite_eq_left ⟨rfl,rfl,rfl⟩,miss]
  have gets : Get (calls field) (ready name) 13 (key "try") (.object 13) 1
      (.normal .undef,after (ready name)) := by
    rw [← result]
    exact ⟨_,.own (o:=accessor) rfl rfl,.getter⟩
  have lookup : (prepared name).node 10 =
      some ((receiver 0).put (key name) (.data (.object 12) true true false)) := rfl
  have run : Body field 0 (ready name) (after (ready name)) :=
    ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,read,miss,caught _ rfl,rfl,result,gets,rfl⟩
  exact ⟨rfl,⟨_,.own lookup (Object.own_put ..),.data⟩,ClassDefinition.install_iff.mp rfl,
    SmSuperSpread.array_iff.mp rfl,.step (SmClassLoop.advance (by decide) (by decide)) run (.stop rfl),
    get_iff.mpr rfl⟩

end Getter

end JsProof.Test262.SmSuperAbsent
