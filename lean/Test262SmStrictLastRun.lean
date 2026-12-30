import Test262SmStrictLastRead

/-!
Allocate the exact own data property first with undefined, then perform the strict initialization Set to positive zero. Ordinary writes can subsequently change the value without changing attributes. The operator applies strictness after [[Delete]] refuses the nonconfigurable slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLast
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

open RegExpConstructor (raw complete)
open RegExpExec (lastKey)
open SmStrictWrites (Store calls props pureExpr deletion)

def proto := 1
def fresh := 2
def empty : Store := ⟨[{}, {prototype:=some 0}],()⟩
def allocated := (empty.allocate (raw proto)).2
def initial := (empty.allocate (complete proto)).2

theorem initialized :
    empty.node fresh = none ∧
      (raw proto).own lastKey = some (.data .undef true false false) ∧
      Set calls allocated fresh lastKey RegExpConstructor.zero (.object fresh) 1
        (.normal true,initial) ∧
      initial.node fresh = some (complete proto) ∧
      (complete proto).own lastKey = some (.data (.primitive (.number .posZero)) true false false) :=
  ⟨empty.allocate_fresh (raw proto),RegExpConstructor.raw_index _,
    RegExpConstructor.set_zero empty proto calls 0,empty.node_allocate _,
    RegExpConstructor.plus_zero _⟩

def updated (n : Nat) :=
  initial.setNode fresh ((complete proto).put lastKey (.data (num n) true false false))

def target := pureExpr (.object fresh)
def name := pureExpr (str "lastIndex")
def operand : Deletion.Evaluation Unit Unit := Deletion.computed target name

def assignment (strict : Bool) (n : Nat) :=
  Assignment.Property.actions props strict target name (pureExpr (num n))

def readBack (_ : V) (h : Store) :=
  Objects.get calls h fresh lastKey (.object fresh) h.nodes.length

def perform (strict : Bool) : Action → Option (Outcome Unit V)
  | .write n => Objects.Compound.chain (Assignment.run (assignment strict n) initial) readBack
  | .remove => (Deletion.run deletion strict operand initial).map (Outcome.map flag)

theorem written (strict : Bool) (n : Nat) :
    Assignment.Executes (assignment strict n) initial (.normal (num n),updated n) ∧
      Get calls (updated n) fresh lastKey (.object fresh) (updated n).nodes.length
        (.normal (num n),updated n) ∧
      (updated n).node fresh = some {prototype:=some proto,properties:=[
        (lastKey,.data (num n) true false false)]} ∧
      perform strict (.write n) = some (.normal (num n),updated n) := by
  cases strict <;> exact ⟨Assignment.run_iff.mp rfl,get_iff.mpr rfl,rfl,rfl⟩

def denial (strict : Bool) : Objects.Completion Bool :=
  if strict then .typeError else .normal false

theorem undeleted (strict : Bool) :
    Deletion.Deletes deletion strict operand initial (denial strict,initial) ∧
      perform strict .remove = some (Outcome.map flag (denial strict,initial)) := by
  cases strict <;> exact ⟨Deletion.run_iff.mp rfl,rfl⟩

def result (strict : Bool) : Action → Outcome Unit V
  | .write n => (.normal (num n),updated n)
  | .remove => Outcome.map flag (denial strict,initial)

theorem exact_result (strict : Bool) (action : Action) :
    perform strict action = some (result strict action) := by
  cases action with
  | write n => exact (written strict n).2.2.2
  | remove => exact (undeleted strict).2

end JsProof.Test262.SmStrictLast
