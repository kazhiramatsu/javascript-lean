import Test262FunctionNameMethodView

/-! Resolve the three formal parameters, their defaults, the prefix
test for a setter formal and the class/object comma policy. The
accepted prefixes are fixed syntax, never arbitrary evaluated code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def Mode.base : Mode → Text
  | .regular => []
  | .generator => [42]
  | .asyncFn => FunctionMetadata.ascii "async"
  | .getter => FunctionMetadata.ascii "get"
  | .setter => FunctionMetadata.ascii "set"

def Plan.lead (p : Plan) : Text :=
  if p.place = .staticSide then
    FunctionMetadata.ascii "static" ++ (if p.mode = .regular then [] else 32::p.mode.base)
  else p.mode.base

def Plan.classHead (p : Plan) : Text :=
  if p.place = .object then [] else FunctionMetadata.ascii "class"

def Plan.formal (p : Plan) : Text :=
  if p.lead = FunctionMetadata.ascii "set" ∨ p.lead = FunctionMetadata.ascii "static set"
  then [118] else []

def Plan.sep (p : Plan) : Text := if p.classHead = [] then [44] else []

def Plan.prototype (p : Plan) : Bool := decide (p.place = .prototype)

def Plan.Valid (p : Plan) :=
  p.formal = (if p.mode = .setter then [118] else []) ∧
  p.sep = (if p.place = .object then [44] else []) ∧
  p.prototype = decide (p.place = .prototype)

theorem valid (p : Plan) : p.Valid := by
  obtain ⟨place,mode⟩ := p
  cases place <;> cases mode <;> exact ⟨rfl,rfl,rfl⟩

def decodeMode (place : Placement) (lead : Text) : Option Plan := do
  let some p := [.regular,.generator,.asyncFn,.getter,.setter].find?
    (fun m => decide ((Plan.mk place m).lead = lead)) | none
  return ⟨place,p⟩

def resolve (lead head : Text) (proto : Bool) : Option Plan := do
  let place := if proto then Placement.prototype
    else if head = [] then .object else .staticSide
  let p ← decodeMode place lead
  guard (p.lead = lead ∧ p.classHead = head ∧ p.prototype = proto)
  return p

theorem resolved {lead head proto p} (ok : resolve lead head proto = some p) :
    p.lead = lead ∧ p.classHead = head ∧ p.prototype = proto ∧ p.Valid := by
  obtain ⟨q,_,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp next
  cases done
  unfold guard at hit
  split at hit
  next eq => exact ⟨eq.1,eq.2.1,eq.2.2,valid _⟩
  next => cases hit

end JsProof.Test262.FunctionNameMethod
