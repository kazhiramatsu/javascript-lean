import JModelArrayLengthEffects
import FlowClassOrdinaryTag
import Test262ArrayPrimitive

/-!
The two conversion hints share one dynamic dispatch. Locate the method
through the real prototype chain, check the receiver, record the call,
then evaluate the selected body. An object return performs a fresh
allocation. Inherited stringification runs the ordinary tag protocol.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayPrimitiveVM
open Flow Objects
open Flow.Linear (effect machine Code)
open ArrayLengthVM (Run run_iff fire dispatched)
open Test262 ArrayPrimitive
open Test262.GeneratorMeta (V num)
variable {m : Methods} {h : Memory} {v self : V} {args : List V} {out : Answer}

abbrev Job (A : Type) := Code Memory (Objects.Completion A)

def get (i : ObjectId) (k : Objects.Key) (v : V) : Job V :=
  .read fun h => OrdinaryAccess.get (fire ArraySize.inert) i k v h.nodes.length

theorem gets (i : ObjectId) (k : Objects.Key) (v : V) (h : Memory) :
    effect (get i k v) h = Objects.get ArraySize.inert h i k v h.nodes.length := by
  rw [get,effect]
  exact Linear.effect_of_implements (OrdinaryAccess.get_iff
    (dispatched ArraySize.inert) i k v h.nodes.length) h

theorem tag_reads : OrdinaryTag.Reads machine tags get := by
  intro i k v h a t
  rw [Linear.runs_iff,gets]
  rfl

def reply : Body → Job V
  | .nat n => .done (.normal (GeneratorMeta.num n))
  | .fail msg => .done (.throwValue (.primitive (.text msg)))
  | .object => .read fun h =>
      let next := h.allocate empty
      .write next.2 (.done (.normal (.object next.1)))

theorem reply_effect (b : Body) (h : Memory) : effect (reply b) h = some (Body.reply h b) := by
  cases b <;> rfl

def event (c : Call) (next : Job V) : Job V :=
  .read fun h => .write (record c h) next

theorem recorded (c : Call) (b : Option Body) (h : Memory) :
    effect (event c (Linear.fetch b reply)) h = b.map (Body.reply (record c h)) := by
  cases b with
  | none => rfl
  | some b => exact reply_effect b _

def choose (m : Methods) (fn : V) : Job V :=
  if fn = .object valueFn then event .number (Linear.fetch m.value reply)
  else if fn = .object stringFn then event .string (Linear.fetch m.string reply)
  else if fn = .object inheritedNumber then event .inheritedNumber (.done (.normal (.object objectId)))
  else if fn = .object inheritedString then
    event .inheritedString (OrdinaryTag.compile tags get (.object objectId))
  else .blocked "unregistered conversion method"

theorem chosen (m : Methods) (v : V) (h : Memory) :
    effect (choose m v) h = dispatch m h v := by
  rw [choose,dispatch]
  by_cases a : v = .object valueFn
  · rw [ite_eq_left a,ite_eq_left a,recorded]
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b : v = .object stringFn
  · rw [ite_eq_left b,ite_eq_left b,recorded]
  rw [ite_eq_right b,ite_eq_right b]
  by_cases c : v = .object inheritedNumber
  · rw [ite_eq_left c,ite_eq_left c]
    rfl
  rw [ite_eq_right c,ite_eq_right c]
  by_cases d : v = .object inheritedString
  · rw [ite_eq_left d,ite_eq_left d]
    exact Linear.effect_of_implements (OrdinaryTag.compiled tag_reads _) _
  rw [ite_eq_right d,ite_eq_right d]
  rfl

def invoke (m : Methods) (fn self : V) (args : List V) : Job V :=
  if self = .object objectId ∧ args = [] then choose m fn else .blocked "wrong conversion call"

theorem invoke_effect (m : Methods) (v self : V) (args : List V) (h : Memory) :
    effect (invoke m v self args) h = (conversion m).call h v self args := by
  rw [invoke,conversion]
  dsimp only
  by_cases ok : self = .object objectId ∧ args = []
  · rw [ite_eq_left ok,ite_eq_left ok,chosen]
  rw [ite_eq_right ok,ite_eq_right ok]
  rfl

theorem target (ran : Run (invoke m v self args) h out) :
    self = .object objectId ∧ args = [] ∧ Run (choose m v) h out := by
  have atCall := run_iff.mp ran
  rw [invoke_effect] at atCall
  obtain ⟨rfl,rfl⟩ := dispatch_receiver atCall
  exact ⟨rfl,rfl,ran⟩

def hooks (m : Methods) : Coercion.Methods EventLog Empty Empty where
  get i k := get i k (.object i)
  callable := (conversion m).callable
  call := invoke m

theorem models (m : Methods) : Coercion.Models machine (hooks m) (conversion m) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i k h a t
    rw [Linear.runs_iff]
    change effect (get i k (.object i)) h = _ ↔ _
    rw [gets]
    rfl
  · intro v self args h a t
    rw [Linear.runs_iff]
    change effect (invoke m v self args) h = _ ↔ _
    rw [invoke_effect]

end JsProof.JSCert.Registered.ArrayPrimitiveVM
