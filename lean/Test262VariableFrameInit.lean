import Test262VariableFrameScope
import Test262GeneratorMetaEval

/-!
Each var starts as undefined. Strict and sloppy reads of an absent identifier on the RHS fail before any global can be created. For the two Boolean operands of &, ToInt32 gives 0 or 1. The RHS always runs, including the assignment under logical not.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableFrame
open Objects (Object)
open GeneratorMeta (key flag num truth unpack repack)
open Values (Text)
open LexicalDynamic (put)
open VariableHoist (allocate selfAssign reference)

def lookup (g : Object) (name : String) : Option V := do
  let some (.data v true true false) := g.own (key name) | none
  pure v

def slot (text : Text) := Objects.Descriptor.data (stringValue text) true true false

def x := key "__x"
def y := key "__y"
def z := key "__z"
def other := key "__something__undefined"

def declared := allocate false [x,y,z]

def conditional (v a b : V) := if truth v then a else b

structure Choices where
  positive : Text
  negative : Text
  equal : Nat
  different : Nat
  expectY : Text
  expectZ : Nat
  first : Text
  second : Text
  last : Text
  deriving Lean.ToExpr

def before (p : Choices) : Option Object := do
  let (.normal _,g) ← selfAssign x declared | none
  let read ← lookup g "__x"
  let t ← put g y (conditional read (stringValue p.positive) (stringValue p.negative))
  let same := GeneratorMeta.strict (← lookup t "__z") (← lookup t "__x")
  put t z (if same then num p.equal else num p.different)

def prior (p : Choices) : Object :=
  {properties := [(x,.data .undef true true false),
    (y,slot p.negative),(z,.data (num p.equal) true true false)]}

theorem initialized_early (p) : before p = some (prior p) := rfl

theorem missing (p) : selfAssign other (prior p) = some (.thrown reference,prior p) :=
  VariableHoist.self_missing rfl

def andThen (left : Bool) (right : Object → Option (Bool × Object)) (g : Object) :
    Option (Bool × Object) := do
  let (b,t) ← right g
  pure (left && b,t)

theorem eager_iff {left right g bad t} : andThen left right g = some (bad,t) ↔
    ∃ b, right g = some (b,t) ∧ bad = (left && b) := by
  constructor
  · intro ok
    obtain ⟨⟨a,u⟩,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨a,ran,rfl⟩
  · rintro ⟨_,h,rfl⟩
    exact repack h rfl

theorem even_false {right g b t} (ran : right g = some (b,t)) :
    andThen false right g = some (false,t) :=
  eager_iff.mpr ⟨b,ran,rfl⟩

def comparePrior (p : Choices) (g : Object) : Option (Bool × Object) := do
  let a := !GeneratorMeta.strict (← lookup g "__y") (stringValue p.expectY)
  andThen a (fun h => do
    let c ← lookup h "__z"
    pure (!GeneratorMeta.strict c (num p.expectZ),h)) g

def setAfter (p : Choices) (g : Object) : Option Object := do
  let t ← put g y (flag true)
  let read ← lookup t "__y"
  put t z (conditional read (stringValue p.first) (stringValue p.second))

def compareLast (p : Choices) (g : Object) : Option (Bool × Object) := do
  let read ← lookup g "__y"
  andThen (!truth read) (fun h => do
    let v := stringValue p.last
    let u ← put h z v
    pure (!truth v,u)) g

def late (s : Text) : Object :=
  {properties := [(x,.data .undef true true false),
    (y,.data (flag true) true true false),(z,slot s)]}

theorem initialized_late (p) : setAfter p (prior p) = some (late p.first) := rfl

theorem final_overwrite (p) : compareLast p (late p.first) = some (false,late p.last) :=
  rfl

def runChoices (p : Choices) : Option Object := do
  let g ← before p
  let (.thrown e,t) ← selfAssign other g | none
  guard (e = reference)
  let (.false,u) ← comparePrior p t | none
  let (.false,w) ← compareLast p (← setAfter p u) | none
  pure w

theorem choices_iff {p g} :
    runChoices p = some g ↔ comparePrior p (prior p) = some (false,prior p) ∧
      g = late p.last := by
  have cmp : comparePrior p (prior p) = some
      (!GeneratorMeta.strict (stringValue p.negative) (stringValue p.expectY) &&
       !GeneratorMeta.strict (num p.equal) (num p.expectZ),prior p) := rfl
  constructor
  · intro ok
    obtain ⟨_,hit,ok⟩ := unpack ok
    rw [initialized_early] at hit
    cases hit
    obtain ⟨⟨r,t⟩,error,ok⟩ := unpack ok
    rw [missing] at error
    cases error
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨⟨b,u⟩,checked,ok⟩ := unpack ok
    cases b
    · have post := Prod.mk.inj (Option.some.inj (checked.symm.trans cmp))
      cases post.2
      obtain ⟨_,mid,ok⟩ := unpack ok
      rw [initialized_late] at mid
      cases mid
      obtain ⟨_,last,ok⟩ := unpack ok
      rw [final_overwrite] at last
      cases last
      cases ok
      exact ⟨checked,rfl⟩
    · cases ok
  · rintro ⟨priorOk,rfl⟩
    exact repack (initialized_early p) (repack (missing p)
      (repack (x := ()) (by simp [guard]) (repack priorOk
        (repack (initialized_late p) (repack (final_overwrite p) rfl)))))

end JsProof.Test262.VariableFrame
