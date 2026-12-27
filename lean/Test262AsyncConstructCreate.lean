import Test262AsyncConstructDynamic
import Test262AsyncEdgeQueue

/-!
The constructor is reached through the async function prototype
graph. Function and constructor entry share CreateDynamicFunction.
Only a successfully compiled executable can be invoked. An uncalled
body containing an assignment is retained only as a parsed body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct
open Values (Datum Text)
open GeneratorMeta (Code Frame World V Store key generatorBase generatorProto
  generatorCtor objectProto functionProto fn link unpack ancestor)

inductive Entry where
  | call | construct
  deriving Repr, Lean.ToExpr

def literal := (AsyncMeta.initial .plain).generator "" {}

def ctor : Option Nat := do
  let (f,h) := literal
  let .object base ← h.parent f | none
  let .object c ← h.data base (key "constructor") | none
  pure c

def allowed (entry : Entry) : Bool :=
  let role := literal.2.role generatorCtor
  match entry with
  | .call => role.callable
  | .construct => role.constructible

def create (entry : Entry) (args : List Text) : Option Product := do
  let c ← ctor
  guard (c = generatorCtor ∧ allowed entry = true)
  compile args

theorem constructor_found :
    literal.2.parent literal.1 = some (.object generatorBase) ∧
    literal.2.data generatorBase (key "constructor") = some (.object generatorCtor) ∧
    ctor = some generatorCtor ∧ allowed .call = true ∧ allowed .construct = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem call_or_construct (entry : Entry) (args : List Text) :
    create entry args = compile args := by
  cases entry <;> rfl

/-- No generated function is invoked until the iterator call. No body
    instruction runs before the first next. -/
def activate (code : Code) (inputs : List Datum) : Option (Frame × World) := do
  let (f,h) := literal.2.generator "anonymous" code
  let (.object id,t) ← h.apply f none inputs | none
  let .iterator (.start frame) := t.role id | none
  pure (frame,t)

def supported : GeneratorMeta.Body → Bool
  | .capture _ => false
  | _ => true

theorem suspended (code : Code) (inputs : List Datum) (ok : supported code.body = true) :
    ∃ t, activate code inputs = some (⟨code,none,inputs⟩,t) ∧
      t.parent 15 = some (.object generatorBase) ∧
      t.data 15 (key "prototype") = some (.object 14) ∧
      t.parent 14 = some (.object generatorProto) ∧
      t.parent 16 = some (.object 14) ∧
      t.role 16 = .iterator (.start ⟨code,none,inputs⟩) := by
  obtain ⟨names,b⟩ := code
  cases b with
  | capture => cases ok
  | _ => exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive First where
  | complete
  | produce (v : Datum)
  deriving Repr, DecidableEq

def firstStep (code : Code) (inputs : List Datum) : Option First := do
  let (frame,t) ← activate code inputs
  match ← GeneratorMeta.runBody t frame with
  | (none,_) => pure .complete
  | (some (.primitive v),_) => pure (.produce v)
  | _ => none

theorem value (n : Nat) (inputs : List Datum) :
    firstStep ⟨[],.yieldNumber n⟩ inputs = some (.produce (.number (.ofNat n))) := rfl

theorem sum (x y z : Values.Number) (more : List Datum)
    (exactSum : CallbackScripts.exactAdd x y = some z) :
    firstStep ⟨["x","y"],.yieldSum "x" "y"⟩ (.number x :: .number y :: more) =
      some (.produce (.number z)) := by
  have step := (suspended ⟨["x","y"],.yieldSum "x" "y"⟩
    (.number x :: .number y :: more) rfl)
  obtain ⟨h,active,_⟩ := step
  unfold firstStep
  rw [active]
  let frame : Frame :=
    ⟨⟨["x","y"],.yieldSum "x" "y"⟩,none,.number x :: .number y :: more⟩
  have eval : GeneratorMeta.runBody h frame = some (some (.primitive (.number z)),h) := by
    change (CallbackScripts.exactAdd x y >>= fun n =>
      some (some (Objects.Value.primitive (.number n)),h)) = _
    rw [exactSum]; rfl
  change (GeneratorMeta.runBody h frame >>= _) = _
  rw [eval]; rfl

/-- Only the SyntaxError prototype and constructor identity are used.
    Allocate distinct objects for the synchronous and generator calls. -/
def errors : World :=
  {helpers := .plain,heap := {extra := (),nodes := [
    {properties := [link 1 false]},
    {properties := [GeneratorMeta.hidden "constructor" (.object 0) true]},
    {prototype := some 1},{prototype := some 1}]}}

def throwsCorrect : Bool :=
  decide (errors.data 2 (key "constructor") = some (.object 0))

def syntaxInstance : Async.Value → Bool
  | .object id => (ancestor errors.heap 1 id 3).getD false
  | _ => false

theorem distinct_errors :
    throwsCorrect = true ∧ syntaxInstance (.object 3) = true ∧
    GeneratorMeta.Chain errors.heap 1 3 3 true ∧
    Objects.Get GeneratorMeta.poisonCall errors.heap 2 (key "constructor")
      (.object 2) 12 (.normal (.object 0),errors.heap) ∧
    Async.Value.same (.object 2) (.object 3) = false :=
  ⟨rfl,rfl,GeneratorMeta.ancestor_iff.mp rfl,
   GeneratorMeta.data_get (h := errors) rfl _,rfl⟩

structure Example where
  accepted : List Text
  immediate : List Text
  rejected : List Text
  deriving Repr, Lean.ToExpr

def attempt (e : Example) : Option Feature := do
  let .assignment a ← create .call e.accepted | none
  let .syntaxError b ← create .call e.immediate | none
  guard (a = b ∧ throwsCorrect = true)
  let .syntaxError c ← create .call e.rejected | none
  guard (a = c)
  pure a


theorem same_error {e : Example} {f : Feature} (h : attempt e = some f) :
    compile e.accepted = some (.assignment f) ∧
    compile e.immediate = some (.syntaxError f) ∧
    compile e.rejected = some (.syntaxError f) ∧ throwsCorrect = true := by
  unfold attempt at h
  obtain ⟨a,accepted,h⟩ := unpack h
  cases a with
  | assignment a =>
    obtain ⟨b,immediate,h⟩ := unpack h
    cases b with
    | syntaxError b =>
      obtain ⟨_,eq,h⟩ := unpack h
      obtain ⟨ab,ok⟩ := AsyncEdge.guard_true eq
      obtain ⟨c,rejected,h⟩ := unpack h
      cases c with
      | syntaxError c =>
        obtain ⟨_,eq',h⟩ := unpack h
        have ac := AsyncEdge.guard_true eq'
        have af : a = f := Option.some.inj h
        subst f; subst b; subst c
        rw [call_or_construct] at accepted immediate rejected
        exact ⟨accepted,immediate,rejected,ok⟩
      | _ => cases h
    | _ => cases h
  | _ => cases h

end JsProof.Test262.AsyncConstruct
