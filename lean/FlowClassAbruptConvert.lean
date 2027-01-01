import FlowClassAbruptOrdinary

/-! An exotic method is tried before ordinary fallback and receives the
    string hint. Its object result is an error. A missing binding stops
    conversion before the first property read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.KeyAbruptFlow
open Values Objects KeyAbrupt
open Flow (Runs)
open Flow.Effect (Implements)

def exoticResult : JSVal → Step
  | .object _ => typeError
  | v => returning v

theorem exotic_iff (v : JSVal) : Models (exoticResult v) (KeyAbrupt.exoticResult v) := by
  cases v with
  | object => exact failed
  | _ => exact normal _

def convertObject (scope : Scope) (id : ObjectId) : Step :=
  method id .exotic fun fn =>
  record [.read id .exotic] <|
    match fn with
    | .primitive .undef | .primitive .null => ordinary scope id [.toString,.valueOf]
    | _ => follow (call scope fn (.object id) [stringHint]) exoticResult

theorem convertObject_iff (scope : Scope) (id : ObjectId) :
    Models (convertObject scope id) (fun h => KeyAbrupt.convertObject scope h id) := by
  intro h out t
  dsimp only [convertObject,KeyAbrupt.convertObject]
  refine method_iff id .exotic ?_
  intro fn
  cases fn
  case' primitive d => cases d
  all_goals
    first
    | exact record_iff _ (ordinary_iff _ _ _)
    | exact followed [.read id .exotic] scope _ (.object id) [stringHint]
        (k := exoticResult) (g := KeyAbrupt.exoticResult) exotic_iff

def toPrimitive (scope : Scope) (v : JSVal) : Step :=
  match v with
  | .object id =>
    if (scope.callable v).isSome then .blocked "function key needs source conversion"
    else convertObject scope id
  | _ => returning v

theorem toPrimitive_iff (scope : Scope) (v : JSVal) :
    Models (toPrimitive scope v) (KeyAbrupt.toPrimitive scope v) := by
  intro h out t
  cases v with
  | object id =>
    dsimp only [toPrimitive,KeyAbrupt.toPrimitive]
    split
    · exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
    · exact convertObject_iff scope id
  | _ => exact normal _

def resolve (scope : Scope) (t : Term) : Step :=
  if lowerName t.name then
    match lookup t.name scope.global.toList with
    | none => .done ⟨.error (.unbound t.name),[.resolve t.name]⟩
    | some v => record [.resolve t.name]
      (if t.call then call scope v .undef [] else returning v)
  else .blocked "unsupported reference"

theorem resolve_iff (scope : Scope) (term : Term) :
    Models (resolve scope term) (fun h => KeyAbrupt.resolve scope h term) := by
  intro h out t
  dsimp only [resolve,KeyAbrupt.resolve,guard]
  cases lowerName term.name with
  | false => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    dsimp only [Option.bind_eq_bind,pure,Option.bind_some]
    cases lookup term.name scope.global.toList with
    | none => exact done _
    | some v =>
      dsimp only
      cases term.call with
      | true => exact record_iff _ (call_iff scope v .undef [])
      | false => exact record_iff _ (normal v)

def computed (scope : Scope) (term : Term) : Step :=
  follow (resolve scope term) (toPrimitive scope)

theorem computed_iff (scope : Scope) (term : Term) :
    Models (computed scope term) (fun h => KeyAbrupt.computed scope h term) :=
  follow_iff (resolve_iff scope term) (g := KeyAbrupt.toPrimitive scope)
    (toPrimitive_iff scope)

end JsProof.Test262.Classes.KeyAbruptFlow
