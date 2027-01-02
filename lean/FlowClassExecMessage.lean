import FlowClassExecCapture
import FlowClassStringJoin

/-! The registered callback receives the matcher as this and exactly
    one text argument. Other identities use ordinary conversion dispatch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.ActionFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms effect sequence)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringFlags (Realm Scope)
open RegExpMatch.AccessFlow (load reads assign assigned assign_effect)
open RegExpIterator (globalId initial)
open RegExpWord (generatorId)
open RegExpExec (execKey)
open PrimitiveHome (key)
variable {A : Type} {r u : Realm} {h t : World} {x : Input} {b : Change A} {y : Handler A}

open StringCalls.ArgumentFlow (applyMethod apply_effect)
abbrev Port (A : Type) := A → ObjectId → Text → OutcomeCode V

def Implements (port : Port A) (f : Callback A) :=
  ∀ b i s h, effect (port b i s) h = f b h i s

variable {port : Port A} {f : Callback A}

def invoke (m : Option (ObjectId × A)) (port : Port A) (fn recv : V)
    (args : List V) : OutcomeCode V :=
  match m with
  | none => applyMethod fn recv
  | some (id,b) =>
    if fn = .object id then
      match recv,args with
      | .object i,[.primitive (.text s)] => port b i s
      | _,_ => .blocked "unsupported callback arguments"
    else applyMethod fn recv

theorem invoke_effect (ok : Implements port f) (m fn recv args h) :
    effect (invoke m port fn recv args) h = call m f h fn recv args := by
  cases m with
  | none => exact apply_effect ..
  | some pair =>
    obtain ⟨id,b⟩ := pair
    dsimp only [invoke,call]
    by_cases same : fn = .object id
    · rw [ite_eq_left same,ite_eq_left same]
      cases recv with
      | symbol | primitive => rfl
      | object i =>
        cases args with
        | nil => rfl
        | cons a xs =>
          cases a with
          | object | symbol => rfl
          | primitive d =>
            cases d <;> try rfl
            cases xs with
            | nil => exact ok _ _ _ _
            | cons => rfl
    rw [ite_eq_right same,ite_eq_right same]
    exact apply_effect ..

end JsProof.Test262.RegExpActions.ActionFlow
