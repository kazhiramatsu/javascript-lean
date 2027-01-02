import FlowErrorFamilyInvoke

/-!
Property ownership observes the instance itself. The constructor helper
checks the tested function as newTarget without invoking its body.
Prototype ancestry takes a separate VM read at each visited identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorFamilyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World Family Role Message Term Expect Helpers Command Event)
open GeneratorMeta (V key str flag fn link)
open Objects (ObjectId Descriptor Key)
open Values (Text)
variable {s t : World} {i : ObjectId} {x : String} {v : V} {m : Message}

open ErrorFamily (Test)

def owns (obj : ObjectId) (k : Text) : Code World Bool := .read fun h =>
  fetch (h.heap.node obj) fun o =>
    match h.role obj with
    | .instanceData =>
      insist (k == GeneratorMeta.ascii "message" || k == GeneratorMeta.ascii "name")
        (.done (o.own (.string k)).isSome)
    | _ => .blocked "own field check requires an Error instance"

theorem owns_eq (obj : ObjectId) (k : Text) (h : World) :
    effect (owns obj k) h = (h.owns obj k).map fun a => (a,h) := by
  rw [owns,effect,World.owns]
  cases h.heap.node obj with
  | none => rfl
  | some o =>
    dsimp only [fetch,Bind.bind,Option.bind]
    cases h.role obj with
    | instanceData =>
      cases (k == GeneratorMeta.ascii "message" || k == GeneratorMeta.ascii "name") <;> rfl
    | _ => rfl

def testCtor (obj : ObjectId) : Code World Bool := .read fun h =>
  insist (h.helpers == .ctor) <| insist (h.role obj).constructible <|
    (prototype obj).bind fun _ =>
      match Constructors.reflectConstructGate .ordinary .ordinary with
      | .proceed => .done true
      | _ => .blocked "Reflect.construct rejected the target"

theorem testCtor_eq (obj : ObjectId) (h : World) :
    effect (testCtor obj) h = (h.testCtor obj).map fun a => (a,h) := by
  rw [testCtor,effect,World.testCtor]
  cases (h.helpers == .ctor) with
  | false => rfl
  | true =>
    cases (h.role obj).constructible with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,insist,ite_eq_left rfl,sequence,prototype_eq]
      cases h.proto obj <;> rfl

def inspect (test : Test) (value : V) : Code World V :=
  match test with
  | .negate => .done (flag (!GeneratorMeta.truth value))
  | other =>
    match value with
    | .object obj => .read fun h =>
      match other with
      | .kind => .done (str (if (h.role obj).callable then "function" else "object"))
      | .tag => .done (h.objectString obj)
      | .parent => fetch (h.heap.node obj) fun o =>
          .done ((o.prototype.map Objects.Value.object).getD (.primitive .null))
      | .ctor => (testCtor obj).bind fun b => .done (flag b)
      | _ => .blocked "unexpected unary test"
    | _ => .blocked "object test requires an object"

theorem inspect_eq (test : Test) (value : V) (h : World) :
    effect (inspect test value) h = (h.inspect test value).map fun a => (a,h) := by
  cases value with
  | object obj =>
    cases test with
    | ctor =>
      dsimp only [inspect,effect,World.inspect]
      rw [sequence,testCtor_eq]
      cases h.testCtor obj <;> rfl
    | parent =>
      dsimp only [inspect,effect,World.inspect]
      cases h.heap.node obj <;> rfl
    | _ => rfl
  | _ => cases test <;> rfl

def ancestor (wanted obj : ObjectId) : Nat → Code World Bool
  | 0 => .blocked "prototype search budget exhausted"
  | n + 1 => .read fun h => fetch (h.heap.node obj) fun o =>
    match o.prototype with
    | none => .done false
    | some parent =>
        if wanted = parent then .done true else ancestor wanted parent n

theorem ancestor_eq (wanted obj : ObjectId) (fuel : Nat) (h : World) :
    effect (ancestor wanted obj fuel) h =
      (GeneratorMeta.ancestor h.heap wanted obj fuel).map fun a => (a,h) := by
  induction fuel generalizing obj with
  | zero => rfl
  | succ n ih =>
    rw [ancestor,effect,GeneratorMeta.ancestor]
    cases h.heap.node obj with
    | none => rfl
    | some o =>
      dsimp only [fetch,Bind.bind,Option.bind]
      cases o.prototype with
      | none => rfl
      | some p =>
        dsimp only
        by_cases eq : wanted = p
        · rw [ite_eq_left eq,ite_eq_left eq]; rfl
        · rw [ite_eq_right eq,ite_eq_right eq]
          exact ih p

end JsProof.Test262.ErrorFamilyComposition
