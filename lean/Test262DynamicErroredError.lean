import Test262DynamicActiveRealm
import Test262ModuleEffects
import ObjectRules
import Test262AsyncPromise

/-!
Allocate one Error with the original string message and prototype. Check inherited constructor identity and the intrinsic promise's inherited then descriptor. Error and promise object identities belong to a single projected realm. The module projection has no static declarations or requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicErrored
open Values
open DynamicActive.Intrinsic (realm key ascii noGetter read)
open Objects (Object)
open Async (Outcome)

abbrev Heap := Objects.Heap Unit

def errorCtor : Object := {prototype := some 7,properties := [
  (key "name",.data (.primitive (.text (ascii "Error"))) false false true),
  (key "prototype",.data (.object 10) false false false)]}

def errorProto : Object := {prototype := some 2,properties := [
  (key "name",.data (.primitive (.text (ascii "Error"))) true false true),
  (key "message",.data (.primitive (.text [])) true false true),
  (key "constructor",.data (.object 9) true false true)]}

def initial : Heap := ⟨realm.nodes ++ [errorCtor,errorProto],()⟩

def error (proto : Nat) (text : Text) : Object :=
  {prototype := some proto,properties := [(key "message",.data (.primitive (.text text)) true false true)]}

structure Failure where
  heap : Heap
  reason : Nat
  deriving Repr

def Failure.outcome (f : Failure) : Outcome := .rejected (.object f.reason)

def raise (h : Heap) (message : Text) : Option Failure := do
  let (.normal (.object proto),t) ← read h 9 (key "prototype") | none
  let (id,u) := t.allocate (error proto message)
  return ⟨u,id⟩

def cause (text : Text) : Failure := ⟨(initial.allocate (error 10 text)).2,11⟩

structure Created (message : Text) (f : Failure) : Prop where
  prototype : Objects.Get noGetter initial 9 (key "prototype") (.object 9) 4
    (.normal (.object 10),initial)
  step : raise initial message = some f
  fresh : initial.node f.reason = none
  descriptor : f.heap.node f.reason = some (error 10 message)
  messageValue : Objects.Get noGetter f.heap f.reason (key "message") (.object f.reason) 4
    (.normal (.primitive (.text message)),f.heap)
  ctor : Objects.Get noGetter f.heap f.reason (key "constructor") (.object f.reason) 4
    (.normal (.object 9),f.heap)

theorem created (message : Text) : Created message (cause message) :=
  ⟨Objects.get_iff.mpr rfl,rfl,rfl,rfl,Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl⟩

def validPromise (h : Heap) :=
  match read h 0 (key "then") with
  | some (.normal (.object 3),_) => true
  | _ => false

def accepts (h : Heap) : Outcome → Bool
  | .rejected (.object id) =>
    match read h id (key "constructor") with
    | some (.normal (.object 9),_) => true
    | _ => false
  | _ => false

theorem detects (message : Text) :
    validPromise (cause message).heap = true ∧
    accepts (cause message).heap (cause message).outcome = true ∧
    accepts (cause message).heap (.rejected (.object 0)) = false ∧
    accepts (cause message).heap (.rejected (.scalar (.text message))) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

structure Action where
  name : String
  text : Text

-- The only action of the dependency is a throw expression. Its
-- projection requires successful module linking and instantiation.
def model : ModuleEffects.Model Action Text (Option Failure) :=
  ⟨fun a => ⟨a.name,[]⟩,fun a => [a.text],fun _ => none,
   fun _ _ prior text => if prior.isNone then some <$> raise initial text else none⟩

def evaluate (name : String) (message : Text) : Option Failure := do
  let some f ← ModuleEffects.complete model [⟨name,message⟩] name | none
  return f

theorem evaluated {name message f} (h : evaluate name message = some f) :
    ModuleEffects.Evaluated model [⟨name,message⟩] name (some f) := by
  unfold evaluate at h
  obtain ⟨out,steps,h⟩ := Objects.Assign.bind_some_iff.mp h
  cases out with
  | none => cases h
  | some value => cases h; exact ModuleEffects.complete_sound _ steps

theorem final_state {name message db sorted init last}
    (run : ModuleEffects.Runs model [⟨name,message⟩] db init sorted last)
    (start : init = none ∨ init = some (cause message)) :
    last = none ∨ last = some (cause message) := by
  induction run with
  | done => exact start
  | @next src code before mid _ _ found active _ ih =>
    obtain ⟨u,member,_,eq⟩ := ModuleEffects.located model found
    rw [List.mem_singleton] at member
    subst u
    subst code
    apply ih
    have step := ModuleEffects.Steps.result model active
    cases before with
    | none =>
      right
      exact Option.some.inj (step.symm.trans rfl)
    | some prior => cases step

theorem evaluated_cause {name message f} (h : evaluate name message = some f) :
    f = cause message := by
  obtain ⟨_,_,_,_,_,_,run⟩ := evaluated h
  cases final_state run (.inl rfl) with
  | inl impossible => cases impossible
  | inr same => exact Option.some.inj same

end JsProof.Test262.DynamicErrored
