import Test262CompoundAccessRealm

/-!
Replay each observation in order. The second counted update starts
in the heap of the first one after an ordinary assignment. A normal
assignment is checked separately for its result and the later read.
Each exception assertion must reach the specified abrupt completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

abbrev Assignment := Objects.Compound.Actions State
  Objects.Compound.Property.Raw Objects.Compound.Property.Location

structure Run where
  start : World
  actions : Assignment
  op : Operator

def Run.exec (p : Run) := Objects.Compound.run p.actions p.op p.start

def Run.success (p : Run) : Option (V × World) := do
  let (.normal v,t) ← p.exec | none
  return (v,t)

def Trial.plan (strict : Bool) (h : World) (trial : Trial) : Run :=
  let (base,t) := trial.base.make h
  let (index,ops,u) := trial.property.make t
  ⟨u,assignments strict ops base index (raiseError trial.rhs),trial.op⟩

def Trial.check (strict : Bool) (h : World) (trial : Trial) : Option World := do
  matchError trial.expected (← (trial.plan strict h).exec)

def checkTrials (strict : Bool) (h : World) : List Trial → Option World
  | [] => some h
  | trial::rest => do checkTrials strict (← trial.check strict h) rest

def indexed (index : Nat) : Option Key := do
  return .string (← ObjectBox.text (num index))

def readAt (h : World) (base : V) (k : Option Key) : Option V := do
  let .object i := base | none
  ObjectBox.read h i (← k)

def assignAt (strict : Bool) (h : World) (base : V) (i : Nat) (value : V) :
    Option World := do
  let (.normal (),u) ← Objects.Compound.Property.write plain strict h (base,← indexed i) value | none
  return u

def Observation.plan (strict : Bool) (h : World) (obj : V) (part : Observation) : Run :=
  ⟨h,assignments strict plain obj increment increment,part.op⟩

def Observation.check (strict : Bool) (h : World) (obj : V) (part : Observation) :
    Option World := do
  let (value,t) ← (part.plan strict h obj).success
  guard (decide (value = part.result))
  guard (decide (readAt t obj (indexed part.index) = some part.stored))
  guard (decide (ObjectBox.lookup t "count" = some part.count))
  return t

def Repetition.start (h : World) (part : Repetition) : V × World :=
  ObjectBox.literalObject (put h "count" (num part.initial)) []

def Repetition.check (strict : Bool) (h : World) (part : Repetition) : Option World := do
  let (obj,s) := part.start h
  let t ← part.first.check strict s obj
  let u ← assignAt strict t obj part.index part.value
  part.second.check strict u obj

def ConversionTrial.plan (strict : Bool) (trial : ConversionTrial) : V × Run :=
  let (index,ops,h) := makeProperty (put CompoundAccess.initial "count" (num trial.initial)) (.counted trial.key)
  let fields := match trial.before with
    | some v => [(GeneratorMeta.key "p",v)]
    | none => []
  let (base,t) := ObjectBox.literalObject h fields
  (base,⟨t,assignments strict ops base (constant index) (constant trial.rhs),trial.op⟩)

def ConversionTrial.check (strict : Bool) (trial : ConversionTrial) : Option World := do
  let (base,plan) := trial.plan strict
  let (_,t) ← plan.success
  guard (decide (ObjectBox.lookup t "count" = some trial.count))
  guard (decide (readAt t base (some (GeneratorMeta.key "p")) = some trial.stored))
  return t

def Program.run (strict : Bool) : Program → Option World
  | .conversion trial => trial.check strict
  | .errors trials part => do
    let h ← checkTrials strict initial trials
    match part with
    | none => return h
    | some test => test.check strict h

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome

def Program.both (p : Program) := p.check false && p.check true
end JsProof.Test262.CompoundAccess
