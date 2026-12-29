import Test262OwnCheckCall
import ObjectLineage
import Test262Globals
import Test262IntrinsicTypeRules
import ObjectDate

/-!
The observable part of an initial realm. Function.prototype is a
separate node between Date and Object.prototype. Only the enumerated
Date keys are queried in this projection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateStatics
open Objects
open GeneratorMeta (V key flag num str ascii)
open OwnCheck (State)
open OwnCheck.Probe (answer)
open Properties (intrinsicArity standard)

def builtin (i : ObjectId) := Descriptor.data (.object i) true false true
def prototype (i : ObjectId) := Descriptor.data (.object i) false false false
def lengthOf (name : String) :=
  Descriptor.data (num ((intrinsicArity name).getD 0)) false false true

def owner : Object := {prototype := some 2,properties := [
  (key "prototype",prototype 6),(key "length",lengthOf "Date"),
  (key "now",builtin 7),(key "parse",builtin 8),(key "UTC",builtin 9),
  (key "name",.data (str "Date") false false true)]}

def base : Object := {prototype := some 2}

def state : State :=
  ⟨[{properties := [(key "hasOwnProperty",builtin 3),(key "isPrototypeOf",builtin 4)]},
    {prototype := some 2, properties := [(key "prototype",prototype 2)]},
    {prototype := some 0},base,base,owner,{prototype := some 0},base,base,base,
    {properties := [(key "Date",builtin 5),(key "Function",builtin 1)]}],{}⟩

def Loads (j : ObjectId) (s : String) (v : V) (fuel : Nat := 1) : Prop :=
  ∀ call, Get call state j (key s) (.object j) fuel (.normal v,state)

structure Ready : Prop where
  arity : intrinsicArity "Date" = some 7
  statics : (standard "Date").take 3 = [⟨["Date"],"now","now",0⟩,
    ⟨["Date"],"parse","parse",1⟩,⟨["Date"],"UTC","UTC",7⟩]
  date : Loads 10 "Date" (.object 5)
  function : Loads 10 "Function" (.object 1)
  parent : Loads 1 "prototype" (.object 2)
  own : Loads 5 "hasOwnProperty" (.object 3) 3
  ancestor : Loads 2 "isPrototypeOf" (.object 4) 2
  length : Loads 5 "length" (num 7)
  nowFn : Loads 5 "now" (.object 7)

theorem ready : Ready := by
  constructor
  · rfl
  · rfl
  all_goals
    intro call
    exact ⟨some ⟨_,.data _ _ _ _⟩,search_iff.mpr rfl,.data⟩

def Parent : Prop :=
  ∀ r, Lineage.isPrototypeOf r state (.object 2) (.object 5) = some (.normal true,state)

theorem parent : Parent := fun _ => rfl

def Own (s : Values.Text) (b : Bool) : Prop :=
  OwnCheck.Probe.Checked OwnCheck.ops OwnCheck.toPrimitive OwnCheck.visible
    .hasOwnProperty (.object 5) (.primitive (.text s)) state (.normal (flag b),state)

theorem own (s : Values.Text) :
    Own s (answer .hasOwnProperty (owner.own (.string s))) := by
  have cv : OwnCheck.Probe.Keyed OwnCheck.ops OwnCheck.toPrimitive state
      (.primitive (.text s)) (.normal (.string s),state) := OwnCheck.Probe.toKey_iff.mp rfl
  exact OwnCheck.Probe.object_result (i := 5) (o := owner) rfl cv rfl

end JsProof.Test262.DateStatics
