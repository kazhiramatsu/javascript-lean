import Test262Delete

/-!
An isolated counterfactual. If evaluation reached the computed key,
its super() would invoke the actual Base constructor, which allocates
a receiver, creates Test262Error and throws before BindThisValue.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteRedirect
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open Objects.Compound.Property (Expression)
open CompoundEnv (referenceError referenceMatch)
open Delete (current thisName)

set_option maxHeartbeats 1400000

def baseStep := declare Delete.initial none
def derivedStep := declare baseStep.2 (some baseStep.1)
def base := baseStep.1
def derived := derivedStep.1
def start := derivedStep.2
def parent := Delete.operations base derived.ctor

/-- Test262's sta.js assigns the string message to a fresh error. -/
def exception (msg : Text) (h : World) : Option (V × World) := do
  let (.throwValue (.object i),u) ← CompoundAccess.raiseError .harness h | none
  let o ← u.node i
  return (.object i,u.setNode i (o.put (key "message") (.fresh (.primitive (.text msg)))))

def liftReply {A : Type} (r : SuperCall.Reply World Unit A) :
    SuperCall.Reply World (Option V) A :=
  match r with
  | (.ok v,t) => (.ok v,t)
  | (.error _,t) => (.error none,t)

/-- A failed setup is distinct from throwing a Javascript object. -/
def operations (msg : Text) : SuperCall.Ops World (Option V) ObjectId Unit ObjectId where
  lookup h := liftReply (parent.lookup h)
  arguments h := liftReply (parent.arguments h)
  constructor := parent.constructor
  typeError := none
  construct h fn args target :=
    match parent.construct h fn args target with
    | (.error _,t) => (.error none,t)
    | (.ok _,t) =>
      match exception msg t with
      | some (err,u) => (.error (some err),u)
      | none => (.error none,t)
  bindThis h obj := liftReply (parent.bindThis h obj)
  elements h obj := liftReply (parent.elements h obj)

def allocation := start.allocate {prototype := some derived.prototype}
def errorId := allocation.2.nodes.length

def Constructed (msg : Text) (u : World) : Prop :=
  parent.lookup start = (.ok base.ctor,start) ∧
  parent.construct start base.ctor () derived.ctor = (.ok allocation.1,allocation.2) ∧
  exception msg allocation.2 = some (.object errorId,u) ∧
  SuperCall.Evaluates (operations msg) derived.ctor start
    (.stopped .construct (some (.object errorId)),u) ∧
  ObjectBox.lookup u thisName = none ∧
  ObjectBox.read u errorId (key "message") = some (.primitive (.text msg)) ∧
  (∃ c, ObjectBox.lookup u "Test262Error" = some (.object c) ∧
        ObjectBox.read u errorId (key "constructor") = some (.object c) ∧
        c ≠ CompoundEnv.ctor)

theorem constructed (msg : Text) : ∃ u, Constructed msg u := by
  refine ⟨_,rfl,rfl,rfl,?_,rfl,rfl,_,rfl,rfl,?_⟩
  · exact .construct (fn := base.ctor) (t := start) (u := start) (args := ())
      rfl rfl rfl rfl
  · exact of_decide_eq_true rfl

def index (msg : Text) : Expression State := fun h =>
  match SuperCall.run (operations msg) derived.ctor h with
  | (.stopped _ (some err),u) | (.initializer _ (some err),u) => some (.throwValue err,u)
  | (.normal _,u) => some (.normal (num 0),u)
  | _ => none

theorem Constructed.key_fails {msg : Text} {u : World} (h : Constructed msg u) :
    index msg start = some (.throwValue (.object errorId),u) := by
  rw [index,h.2.2.2.1.run]

theorem Constructed.not_reference {msg : Text} {u : World} (h : Constructed msg u) :
    referenceMatch u (.object errorId) = false := by
  obtain ⟨_,_,_,_,_,_,c,_,read,ne⟩ := h
  rw [referenceMatch,read]
  have diff : some (Value.object c) ≠ some (.object CompoundEnv.ctor) := by
    intro eq
    cases eq
    exact ne rfl
  exact decide_eq_false diff
end JsProof.Test262.DeleteRedirect
