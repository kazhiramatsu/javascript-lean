import Test262SmSuperEvalSpread
import Test262SmSuperEvalAccessTrace

/-!
The same receiver survives three calls. The direct eval and arrow paths each restart from the preceding result heap, including the exhausted iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)

namespace Drive
def Select (h : Store) (name : String) (f : Nat) := Finds h 23 name f 2
def Got (xs) (name : String) (v : V) :=
  Get deny (last xs) 23 (key name) recv 1 (.normal v,last xs)

structure Before (h : Store) (name : String) (f : Nat) (xs : List Object) : Prop where
  select : Select h name f
  startReset : Select h "reset" 21
  writes : reset h = some (cleared xs)

structure Checked (xs : List Object) (expected : Nat) : Prop where
  select : Select (last xs) "asserts" 22
  invoked : Got xs "methodCalled" (flag true)
  getter : Got xs "getterCalled" (flag true)
  setter : Got xs "setterCalled" (flag true)
  number : Got xs "_prop" (num expected)

theorem checked_iff (xs n) : HarnessSelf.equal (num 1) (num n) = true ↔ Checked xs n := by
  have got : Got xs "_prop" (num 1) := get_iff.mpr rfl
  rw [matchValue got]
  exact ⟨fun h => ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,h⟩,
    Checked.number⟩

abbrev tail (p : Exercise) := extra p.spread
abbrev eval (p : Exercise) := Evaluated owner (body p) p.program (.drive p.claims)
    (cleared (tail p)) (num 0) (last (tail p))

structure ArrowPath (p : Exercise) : Prop where
  inputs : p.captured = p.claims
  lexical : FoundMethod owner [.arrow,.method owner]
  scope : seek [.arrow,.method owner] = some owner
  expression : body p owner (.drive p.captured) (cleared (tail p)) =
    some (.normal (num 0),last (tail p))

structure Trace (p : Exercise) : Prop where
  created : Built
  test : Before initial "test" 18 []
  direct : SpreadPath p
  first : Checked (tail p) p.after
  testInEval : Before (last (tail p)) "testInEval" 19 (tail p)
  shared : Path p (tail p)
  dynamic : eval p
  second : Checked (tail p) p.after
  testInArrow : Before (last (tail p)) "testInArrow" 20 (tail p)
  captured : ArrowPath p
  final : Checked (tail p) p.after

def check (p : Exercise) :=
  decide (p.spread = p.claims) && (decide (decode p.program = some (.drive p.claims)) &&
    (decide (p.captured = p.claims) && HarnessSelf.equal (num 1) (num p.after)))

theorem check_iff {p} : check p = true ↔ Trace p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decode_iff,checked_iff (tail p)]
  constructor
  · rintro ⟨a,b,c,d⟩
    have steps := path p (tail p)
    exact ⟨built,⟨get_iff.mpr rfl,get_iff.mpr rfl,initial_reset⟩,direct a,d,
      ⟨get_iff.mpr rfl,get_iff.mpr rfl,next_reset _⟩,steps,evaluated b rfl steps.result,d,
      ⟨get_iff.mpr rfl,get_iff.mpr rfl,next_reset _⟩,
      ⟨c,.lexical .here,rfl,by rw [c];exact steps.result⟩,d⟩
  · exact fun t => ⟨t.direct.inputs,t.dynamic.source,t.captured.inputs,t.final⟩

end Drive

end JsProof.Test262.SmSuperEval
