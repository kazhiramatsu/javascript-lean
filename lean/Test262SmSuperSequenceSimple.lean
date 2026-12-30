import Test262SmSuperSequenceAssign

/-!
The descriptor would throw if written immediately. Resolve a reference, delete the configurable setter on the right-hand side, then write in the updated state. The arrow calls are represented by their evaluated bodies.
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

def text (s : Text) : V := .primitive (.text s)

def calls (p : Program) : Calls Unit := fun f recv args h =>
  match f,recv,args with
  | 27,.object 23,[_] => (.throwValue (text p.pig),h)
  | 29,.object 23,[] => match localWrite 28 (flag true) h with
    | some (.normal _,t) => (.normal (text p.getter),t)
    | _ => (.typeError,h)
  | 30,.object 23,[_] => (.throwValue (text p.horse),h)
  | _,_,_ => (.typeError,h)
def ops (p : Program) := {hooks with calls:=calls p}

def remove (k : String) : Expression Unit := fun h => do
  let (.normal (.object i),t) ← Objects.get deny h 12 (key "prototype") (.object 12) h.nodes.length
    | none
  let (.normal true,u) ← Deletion.remove t i (key k) | none
  pure (.normal (flag true),u)

def setOnly : Properties.Fields := {configurable:=some true,setter:=some (some 27)}
def installed := root.put (key "piggy") setOnly.complete
def allocated (n : Nat) := ((fourth n).allocate (fn 1 "set" 0)).2
def boobyTrap (n : Nat) := (allocated n).setNode 11 installed
def deleted (n : Nat) := (boobyTrap n).setNode 11 root
def withPig (n : Nat) := (changed n).put (key "piggy") (.fresh (flag true))
def fifth (n : Nat) := (deleted n).setNode 23 (withPig n)
def simpleOp (p : Program) :=
  SuperRef.assignment (ops p) true 14 self (constant (str "piggy")) (remove "piggy")

structure Plain (p : Program) : Prop where
  selected : called (fourth p.result) "testAssignProp" 21
  before : Finds (fourth p.result) 12 "prototype" 11 1
  install : Properties.Applies .object (allocated p.result) 11 (key "piggy")
    setOnly (.normal (.object 11),boobyTrap p.result)
  premature : Set (calls p) (boobyTrap p.result) 11 (key "piggy") (flag true) recv 1
    (.throwValue (text p.pig),boobyTrap p.result)
  removal : Deletion.Removed (boobyTrap p.result) 11 (key "piggy") (.normal true,deleted p.result)
  evaluate : remove "piggy" (boobyTrap p.result) = some (.normal (flag true),deleted p.result)
  write : Set (calls p) (deleted p.result) 11 (key "piggy") (flag true) recv 2
    (.normal true,fifth p.result)
  assigned : Assignment.Executes (simpleOp p) (boobyTrap p.result) (.normal (flag true),fifth p.result)
  missing : root.own (key "piggy") = none ∧ (fifth p.result).node 11 = some root
  onReceiver : got (fifth p.result) "piggy" (flag true)

set_option maxHeartbeats 1400000 in
theorem plain (p : Program) : Plain p :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,Properties.applyOne_iff.mp rfl,set_iff.mpr rfl,
    Deletion.remove_iff.mp rfl,rfl,set_iff.mpr rfl,Assignment.run_iff.mp rfl,
    ⟨rfl,rfl⟩,get_iff.mpr rfl⟩

end JsProof.Test262.SmSuperSequence
