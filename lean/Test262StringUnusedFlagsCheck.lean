import Test262StringUnusedFlagsDispatch

/-! Each assertion re-reads the variable, then any requested field. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringUnusedFlags
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringNormalArgument (method found)
open RegExpTemplate (Frame library)
open StringProtocolOverride (site missing)

structure Expect where
  field : Option Key
  want : Values.Datum
  deriving Lean.ToExpr

structure Row where
  subject : Text
  input : Input
  extra : List Text
  assertions : List Expect
  deriving Lean.ToExpr

def Row.args (r : Row) := r.input.required ++ r.extra

def expect (n : String) (h : World) (v : Objects.Value) (a : Expect) :=
  (binding n v).check h && match a.field,v with
    | none,_ => decide (v = .primitive a.want)
    | some k,.object i => (Lookup.mk i k (.primitive a.want)).check h
    | _,_ => false

inductive Seen (n : String) (h : World) (v : Objects.Value) (a : Expect) : Prop
  | direct : (binding n v).Read h → a.field = none → v = .primitive a.want → Seen n h v a
  | field : (binding n v).Read h → a.field = some k → v = .object i →
      (Lookup.mk i k (.primitive a.want)).Read h → Seen n h v a

theorem seen (ok : expect n h v a = true) : Seen n h v a := by
  obtain ⟨varRead,test⟩ := Bool.and_eq_true_iff.mp ok
  split at test
  next absent => exact .direct (Lookup.read varRead) absent (of_decide_eq_true test)
  next _ _ field => exact .field (Lookup.read varRead) field rfl (Lookup.read test)
  next => cases test

def inspect (n : String) (h : World) (v : Objects.Value) : List Expect → Bool
  | [] => true
  | a::rest => expect n h v a && inspect n h v rest

theorem inspected (ok : inspect n h v xs = true) : ∀ a ∈ xs, Seen n h v a := by
  induction xs with
  | nil => intro _ h;cases h
  | cons a rest ih =>
    obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp ok
    intro x mem
    cases mem with
    | head => exact seen hd
    | tail _ more => exact ih tl x more

def loop (n : String) (h : World) : List Row → Option World
  | [] => some h
  | r::rest => do
    let (v,u) ← call r.subject h r.input.method r.args
    let t ← place u n v
    guard (inspect n t v r.assertions)
    loop n t rest

inductive Ran (n : String) : World → List Row → World → Prop
  | done : Ran n h [] h
  | more : Called r.subject h r.input.method r.args v u →
      call r.subject h r.input.method r.input.required = some (v,u) →
      Placed u n v t → (∀ a ∈ r.assertions, Seen n t v a) →
      Ran n t rows w → Ran n h (r::rows) w

theorem ran (ok : loop n h rows = some w) : Ran n h rows w := by
  induction rows generalizing h with
  | nil => cases ok;exact .done
  | cons r rest ih =>
    rw [loop] at ok
    obtain ⟨⟨v,u⟩,a,b⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,c,d⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    exact .more (called a) ((suffix r.input r.subject h r.extra).symm.trans a)
      (placed c) (inspected (GeneratorMeta.guarded e)) (ih f)

end JsProof.Test262.StringUnusedFlags
