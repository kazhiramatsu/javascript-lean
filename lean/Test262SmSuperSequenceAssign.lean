import Test262SmSuperSequenceCalls

/-!
A simple super assignment saves its base and key before evaluating the right-hand side. Retain the changed prototype and the mutated lexical cell even after using the old reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSequence
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDispatch (Changed update_iff number)

def prop (n : Nat) := (counted 2).put (key "prop") (.fresh (num n))
def lost := sever plusTwo
def stored (n : Nat) := lost.setNode 23 (prop n)
def third (n : Nat) := restore (stored n)
def elementOp (n : Nat) :=
  SuperRef.assignment hooks true 14 self (constant (str "prop")) (ruin n)

structure AssignmentStep (n : Nat) : Prop where
  called : called plusTwo "testElemAssign" 19
  resolves : SuperRef.resolve 14 self (constant (str "prop")) plusTwo =
    some (.normal (SmSuperHome.raw 11 "prop" recv),plusTwo)
  argument : Ruined plusTwo n lost
  ifLate : SuperRef.resolve 14 self (constant (str "prop")) lost =
    some (.normal ⟨.primitive .null,str "prop",recv⟩,lost)
  writes : Set deny lost 11 (key "prop") (num n) recv lost.nodes.length (.normal true,stored n)
  run : Assignment.Executes (elementOp n) plusTwo (.normal (num n),stored n)
  got : got (stored n) "prop" (num n)
  reset : Reset (stored n) (third n)

set_option maxHeartbeats 900000 in
theorem assignmentStep (n : Nat) : AssignmentStep n :=
  ⟨get_iff.mpr rfl,rfl,⟨get_iff.mpr rfl,update_iff.mp rfl,rfl⟩,rfl,
    set_iff.mpr rfl,Assignment.run_iff.mp rfl,get_iff.mpr rfl,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl,update_iff.mp rfl⟩⟩

-- A lexical binding is an inaccessible store cell. The two constant
-- key expressions in the source read and update this same location.
def slot := key "value"
def cell (v : V) : Object := {properties:=[(slot,.fresh v)]}
def localValue (i : Nat) : Expression Unit := fun h =>
  Objects.get deny h i slot (.object i) 1
def localWrite (i : Nat) (v : V) : Expression Unit := fun h => do
  let (.normal true,t) ← Objects.set deny h i slot v (.object i) 1 | none
  pure (.normal v,t)

def before (n : Nat) := ((third n).allocate (cell (str "prop1"))).2
def reassigned (n : Nat) := (before n).setNode 26 (cell (str "prop2"))
def changed (n : Nat) := (prop n).put (key "prop1") (.fresh (num 0))
def fourth (n : Nat) := (reassigned n).setNode 23 (changed n)
def effect : Expression Unit := fun h =>
  Objects.Compound.chain (localWrite 26 (str "prop2") h) fun _ t => some (.normal (num 0),t)
def localOp := SuperRef.assignment hooks true 14 self (localValue 26) effect

structure SavedKey (n : Nat) : Prop where
  invoke : called (third n) "testAssignElemPropValChange" 20
  old : localValue 26 (before n) = some (.normal (str "prop1"),before n)
  resolves : SuperRef.resolve 14 self (localValue 26) (before n) =
    some (.normal (SmSuperHome.raw 11 "prop1" recv),before n)
  rhs : effect (before n) = some (.normal (num 0),reassigned n)
  now : localValue 26 (reassigned n) = some (.normal (str "prop2"),reassigned n)
  run : Assignment.Executes localOp (before n) (.normal (num 0),fourth n)
  stored : got (fourth n) "prop1" (num 0)
  untouched : Get deny (fourth n) 23 (key "prop2") recv 4 (.normal .undef,fourth n)

set_option maxHeartbeats 1200000 in
theorem savedKey (n : Nat) : SavedKey n :=
  ⟨get_iff.mpr rfl,rfl,rfl,rfl,rfl,Assignment.run_iff.mp rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.SmSuperSequence
