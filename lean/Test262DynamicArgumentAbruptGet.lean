import Test262RuntimeEnv
import Test262ModuleAsyncLex
import Test262DynamicOptionInterrupt
import Test262DynamicOptionErrors

/-!
GetValue in two function bodies with no bindings of their own for the selected identifiers. One reference crosses an ordinary accessor. The other is absent from the fresh realm. The heap contains the receiver, getter, error prototypes and constructors. A call appends the thrown object and records one invocation. The native ReferenceError projects only its prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgumentAbrupt
open Values
open DynamicOption (ascii constructorKey)
open Objects (Object)

structure Subject where
  binding : String
  property : String
  message : Text
  missing : String
  deriving Repr

def declaration (p : Subject) : Runtime.Binding := ⟨.constant,p.binding⟩

def initialized (p : Subject) : Runtime.State :=
  {lexical := [(p.binding,⟨false,some .opaqueObject⟩)]}

def prepare (p : Subject) : Option Runtime.State := do
  let init := Runtime.instantiate [declaration p]
  guard init.error.isNone
  let done ← Runtime.initializeSlot init.state (declaration p) .opaqueObject
  guard done.error.isNone
  return done.state

theorem prepared {p} (allowed : Runtime.restricted p.binding = false) :
    prepare p = some (initialized p) := by
  have instantiate : Runtime.instantiate [declaration p] =
      Runtime.normal {lexical := [(p.binding,⟨false,none⟩)]} := by
    unfold Runtime.instantiate
    change (if (true && Runtime.restricted p.binding || false) = true then _ else _) = _
    rw [allowed]; rfl
  have found : Runtime.find p.binding [(p.binding,⟨false,none⟩)] = some ⟨false,none⟩ := by
    unfold Runtime.find
    rw [ite_eq_left rfl]
  have resolve :
      Runtime.resolve {lexical := [(p.binding,⟨false,none⟩)]} p.binding = .globalLexical := by
    unfold Runtime.resolve
    simp only [found]
    rfl
  have init_ok :
      Runtime.initializeSlot {lexical := [(p.binding,⟨false,none⟩)]} (declaration p)
        .opaqueObject = some (Runtime.normal (initialized p)) := by
    unfold Runtime.initializeSlot declaration
    dsimp only
    rw [resolve]
    unfold Runtime.locate
    dsimp only
    rw [found]
    change some (Runtime.normal {lexical := Runtime.update p.binding ⟨false,some .opaqueObject⟩ [(p.binding,⟨false,none⟩)]}) = _
    unfold Runtime.update
    rw [ite_eq_left rfl]; rfl
  unfold prepare
  rw [instantiate]
  change (do
    let done ← Runtime.initializeSlot {lexical := [(p.binding,⟨false,none⟩)]}
      (declaration p) .opaqueObject
    guard done.error.isNone
    pure done.state) = _
  rw [init_ok]; rfl

theorem references {p : Subject} (fresh : p.missing ≠ p.binding) :
    Runtime.get (initialized p) p.binding = .ok .opaqueObject ∧
    Runtime.resolve (initialized p) p.missing = .unresolvable ∧
    Runtime.get (initialized p) p.missing = .error .reference := by
  have found : Runtime.find p.binding (initialized p).lexical = some ⟨false,some .opaqueObject⟩ := by
    unfold initialized Runtime.find
    rw [ite_eq_left rfl]
  have absent : Runtime.find p.missing (initialized p).lexical = none := by
    unfold initialized Runtime.find
    rw [ite_eq_right fresh]; rfl
  have bound : Runtime.resolve (initialized p) p.binding = .globalLexical := by
    unfold Runtime.resolve
    rw [found]; rfl
  have unbound : Runtime.resolve (initialized p) p.missing = .unresolvable := by
    unfold Runtime.resolve
    rw [absent]; rfl
  refine ⟨?_,unbound,?_⟩
  · unfold Runtime.get
    rw [bound]
    exact congrArg (fun s => match s with
      | some ⟨_, some v⟩ => Except.ok v
      | _ => Except.error Runtime.Error.reference) found
  · unfold Runtime.get
    rw [unbound]; rfl

abbrev Heap := Objects.Heap Nat

def getterKey (p : Subject) := Objects.Key.string (ascii p.property)

def descriptor := Objects.Descriptor.accessor (some 1) none true true

def realm (p : Subject) : Heap :=
  ⟨[(Object.put {} (getterKey p) descriptor),{},
    {properties := [(constructorKey,.data (.object 4) true false true)]},
    {properties := [(constructorKey,.data (.object 5) true false true)]},{},{}],0⟩

def customError (message : Text) : Object :=
  {prototype := some 2,
    properties := [(.string (ascii "message"),.fresh (.primitive (.text message)))]}

def referenceError : Object := {prototype := some 3}

def calls (message : Text) : Objects.Calls Nat
  | 1,.object 0,[],h =>
    let (i,h') := h.allocate (customError message)
    (.throwValue (.object i),{h' with extra := h.extra + 1})
  | _,_,_,h => (.typeError,h)

def afterGetter (p : Subject) : Heap :=
  {((realm p).allocate (customError p.message)).2 with extra := 1}

def afterBoth (p : Subject) : Heap := ((afterGetter p).allocate referenceError).2

theorem propertyRead (p : Subject) :
    Objects.Get (calls p.message) (realm p) 0 (getterKey p) (.object 0) 1
      (.throwValue (.object 6),afterGetter p) :=
  ⟨some ⟨0,descriptor⟩,.own rfl (Object.own_put _ _ _),.getter⟩

theorem constructors (p : Subject) :
    Objects.Get (calls p.message) (afterGetter p) 6 constructorKey (.object 6) 2
      (.normal (.object 4),afterGetter p) ∧
    Objects.Get (calls p.message) (afterBoth p) 7 constructorKey (.object 7) 2
      (.normal (.object 5),afterBoth p) :=
  ⟨Objects.get_iff.mpr rfl, Objects.get_iff.mpr rfl⟩

end JsProof.Test262.DynamicArgumentAbrupt
