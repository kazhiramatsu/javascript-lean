import Test262SmSuperSequenceSimple

/-!
A compound operation reads before evaluating the right-hand side. The getter updates its captured binding. The right-hand side removes that descriptor, addition concatenates the two texts, and ordinary Set creates a data property on the receiver.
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

def access : Properties.Fields :=
  {configurable:=some true,getter:=some (some 29),setter:=some (some 30)}
def pair := root.put (key "horse") access.complete
def initialized (n : Nat) := ((fifth n).allocate (cell (flag false))).2
def prepared (n : Nat) := stack ready [withPig n,SmSuperAbsent.issue,arrow,cell (str "prop2"),
  fn 1 "set" 0,cell (flag false),fn 1 "get" 0,fn 1 "set" 0]
def armed (n : Nat) := (prepared n).setNode 11 pair
def observed (n : Nat) := (armed n).setNode 28 (cell (flag true))
def cleared (n : Nat) := (observed n).setNode 11 root
def join (p : Program) := text (p.getter ++ p.suffix)
def result (p : Program) := (withPig p.result).put (key "horse") (.fresh (join p))
def final (p : Program) := (cleared p.result).setNode 23 (result p)

def rhs (p : Program) : Expression Unit := fun h =>
  Objects.Compound.chain (remove "horse" h) fun _ t => some (.normal (text p.suffix),t)

def calculate : Compound.Property.Operation Unit := fun h op x y =>
  Objects.Compound.calculate SmSuperUpdate.arithmetic op h x y
def compoundOp (p : Program) :=
  SuperRef.compound (ops p) true 14 self (constant (str "horse")) (rhs p) calculate

structure Combined (p : Program) : Prop where
  selected : called (fifth p.result) "testCompoundAssignProp" 22
  before : Finds (initialized p.result) 12 "prototype" 11 1
  build : prepared p.result = stack (initialized p.result) [fn 1 "get" 0,fn 1 "set" 0]
  install : Properties.Applies .object (prepared p.result) 11 (key "horse")
    access (.normal (.object 11),armed p.result)
  unobserved : localValue 28 (armed p.result) = some (.normal (flag false),armed p.result)
  getter : Get (calls p) (armed p.result) 11 (key "horse") recv 1
    (.normal (text p.getter),observed p.result)
  wouldThrow : Set (calls p) (observed p.result) 11 (key "horse") (join p) recv 1
    (.throwValue (text p.horse),observed p.result)
  remove : Deletion.Removed (observed p.result) 11 (key "horse") (.normal true,cleared p.result)
  right : rhs p (observed p.result) = some (.normal (text p.suffix),cleared p.result)
  add : Objects.Compound.Calculated SmSuperUpdate.arithmetic .add (cleared p.result)
    (text p.getter) (text p.suffix) (.normal (join p),cleared p.result)
  write : Set (calls p) (cleared p.result) 11 (key "horse") (join p) recv 2 (.normal true,final p)
  compound : Objects.Compound.Executes (compoundOp p) (.binary .add) (armed p.result)
    (.normal (join p),final p)
  flagSet : localValue 28 (final p) = some (.normal (flag true),final p)
  parent : (final p).node 11 = some root ∧ root.own (key "horse") = none
  receiver : got (final p) "horse" (join p)

set_option maxHeartbeats 1800000 in
theorem sequence (p : Program) :
    Objects.Compound.Executes (compoundOp p) (.binary .add) (armed p.result)
      (.normal (join p),final p) := by
  refine .normal (x:=SmSuperHome.raw 11 "horse" recv) (t:=armed p.result) rfl ?_
  refine .normal (x:=(SmSuperHome.location 11 "horse" recv,text p.getter))
    (t:=observed p.result) rfl (.eval rfl ?_)
  refine .normal (x:=text p.suffix) (t:=cleared p.result) rfl ?_
  refine Objects.Compound.Flow.normal (x:=join p) (t:=cleared p.result) rfl ?_
  exact .normal (x:=()) (t:=final p) rfl rfl

set_option maxHeartbeats 1500000 in
theorem combined (p : Program) : Combined p :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,Properties.applyOne_iff.mp rfl,rfl,get_iff.mpr rfl,
    set_iff.mpr rfl,Deletion.remove_iff.mp rfl,rfl,Objects.Compound.calculate_iff.mp rfl,
    set_iff.mpr rfl,sequence p,rfl,⟨rfl,rfl⟩,get_iff.mpr rfl⟩

end JsProof.Test262.SmSuperSequence
