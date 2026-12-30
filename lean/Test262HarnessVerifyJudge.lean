import Test262HarnessVerifySetup

/-!
Only a supplied undefined descriptor requests absence. A short argument
list fails before getOwnPropertyDescriptor. In value checks both mismatches
are collected in order, even if the descriptor comparison failed. For
errors where only the constructor can be read the message is projected
away. The diagnostic branch is restricted to an explicit value check.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessVerify
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (asValue)
open HarnessArray (Decision)
open TryCatch (World)
open DescriptorScripts (readKey)

inductive Expected where
  | absent | unsupported (value : Datum) | symbol
  | empty | value (v : Datum)
  deriving Lean.ToExpr

inductive Call where
  | short (target : Bool) (name : Option Text)
  | provided (target : Receiver) (name : Text) (expected : Expected)
  deriving Lean.ToExpr

def description : Descriptor → V
  | .data v .. => v
  | .accessor .. => .undef

def messages (x rendered : Text) (descriptor value : Bool) : Decision :=
  let a := x ++ ascii " descriptor value should be " ++ rendered
  let b := x ++ ascii " value should be " ++ rendered
  match descriptor,value with
  | true,true => .pass
  | true,false => .fail b
  | false,true => .fail a
  | false,false => .fail (a ++ ascii "; " ++ b)

def checkValue (h : Store) (i : ObjectId) (x : Text) (d : Descriptor) (v : Datum) :
    Option (Decision × Store) := do
  let first := Test262.Properties.same (.primitive v) (description d)
  let (seen,t) ← readKey h i (.string x)
  let second := Test262.Properties.same (.primitive v) seen
  let rendered ← DescriptorScripts.primitiveText v
  return (messages x rendered first second,t)

def present (h : Store) (i : ObjectId) (x : Text) (d : Descriptor) :
    Expected → Option (Decision × Store)
  | .absent => some (.fail [],h)
  | .empty => some (.pass,h)
  | .value v => checkValue h i x d v
  | .unsupported v => do
    guard (decide (v ≠ .undef))
    guard (decide (v = .null) || DescriptorScripts.typeofValue h (.primitive v) != "object")
    return (.fail [],h)
  | .symbol => do
    let s := h.extra.symbols
    let t := {h with extra := {h.extra with symbols := s + 1}}
    guard (DescriptorScripts.typeofValue t (.symbol s) != "object")
    return (.fail [],t)

def provided (h : Store) (i : ObjectId) (x : Text) (e : Expected) : Option (Decision × Store) := do
  let o ← h.node i
  match o.own (.string x) with
  | none => match e with
    | .absent => return (.pass,h)
    | _ => return (.fail [],h)
  | some d => present h i x d e

def invoke (h : Store) : Call → Option (Decision × Store)
  | .short target name => do
    if target then
      let _ ← DescriptorScripts.lookup h "Object"
    else guard name.isNone
    let count := target.toNat + name.isSome.toNat
    guard (count < 3)
    return (.fail [],h)
  | .provided receiver x e => do
    guard (receiver.valid x)
    let (i,t) ← receiver.load h
    provided t i x e

theorem absent_iff {h i o x} (hit : h.node i = some o) :
    provided h i x .absent = some (.pass,h) ↔ o.own (.string x) = none := by
  unfold provided
  rw [hit]
  change (match o.own (.string x) with
    | none => some (Decision.pass,h)
    | some d => present h i x d .absent) = _ ↔ _
  cases o.own (.string x) with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some d => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩

theorem successful_value {h i x d v t} (ok : checkValue h i x d v = some (.pass,t)) :
    description d = .primitive v ∧ readKey h i (.string x) = some (.primitive v,t) := by
  unfold checkValue at ok
  obtain ⟨⟨seen,s⟩,read,rest⟩ := unpack ok
  obtain ⟨r,_,last⟩ := unpack rest
  have eq := Option.some.inj last
  change (messages x r (Test262.Properties.same (.primitive v) (description d))
    (Test262.Properties.same (.primitive v) seen),s) = (.pass,t) at eq
  cases a : Test262.Properties.same (.primitive v) (description d) <;>
    cases b : Test262.Properties.same (.primitive v) seen <;> rw [a,b] at eq <;>
    try cases eq
  have ref := (Test262.Properties.same_iff _ _).mp b
  subst seen
  exact ⟨((Test262.Properties.same_iff _ _).mp a).symm,read⟩

end JsProof.Test262.HarnessVerify
