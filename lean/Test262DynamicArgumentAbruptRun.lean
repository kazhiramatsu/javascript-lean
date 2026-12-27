import Test262DynamicArgumentAbruptGet

/-!
Execute the argument and GetValue before allocating a promise. The normal branch for a string delegates to the existing import algorithm. Each assert.throws reads the inherited constructor, compares its identity and carries the updated heap into the following statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgumentAbrupt
open Values
open DynamicOption (constructorKey Specifier)
open DynamicOption.Interrupt (Store Exit continueWith)

-- The argument is obtained before EvaluateImportCall consults the
-- capability constructor. The option expression is absent here.
def resume (s : Store) : Except Exit Specifier → Option (DynamicOption.Interrupt.Result × Store)
  | .error exit => some (.abrupt exit,s)
  | .ok spec => continueWith s spec (.ok .omitted)

theorem abrupt (s : Store) (e : Exit) : resume s (.error e) = some (.abrupt e,s) := rfl

theorem regular (s : Store) (name : Text) :
    resume s (.ok (.text name)) = some (.normal (.request name []),
      {s with fresh := s.fresh+1, calls := s.calls ++ [(name,[])]}) :=
  rfl

def asValue : Objects.Completion Objects.Value → Option (Except Exit Specifier)
  | .throwValue e => some (.error (.error e))
  | .normal (.primitive (.text t)) => some (.ok (.text t))
  | _ => none

abbrev Observation := DynamicOption.Interrupt.Result × Store × Heap

def first (p : Subject) (env : Runtime.State) (s : Store) : Option Observation := do
  let .ok .opaqueObject := Runtime.get env p.binding | none
  let (v,h) ← Objects.get (calls p.message) (realm p) 0 (getterKey p) (.object 0) 1
  let (r,t) ← resume s (← asValue v)
  return (r,t,h)

def second (p : Subject) (env : Runtime.State) (s : Store) (h : Heap) :
    Option Observation := do
  let .unresolvable := Runtime.resolve env p.missing | none
  let .error .reference := Runtime.get env p.missing | none
  let (id,h') := h.allocate referenceError
  let (r,t) ← resume s (.error (.error (.object id)))
  return (r,t,h')

theorem evaluated {p : Subject} (s : Store) (fresh : p.missing ≠ p.binding) :
    first p (initialized p) s = some (.abrupt (.error (.object 6)),s,afterGetter p) ∧
    second p (initialized p) s (afterGetter p) = some (.abrupt (.error (.object 7)),s,afterBoth p) := by
  obtain ⟨binding,missing,reference⟩ := references fresh
  constructor
  · unfold first
    rw [binding,Objects.get_iff.mp (propertyRead p)]
    rfl
  · unfold second
    rw [missing,reference]
    rfl

def catches (p : Subject) (expected : Nat) : Observation → Option (Store × Heap)
  | (.abrupt (.error (.object i)),s,h) => do
    let (.normal (.object id),h') ← Objects.get (calls p.message) h i constructorKey (.object i) 2
      | none
    guard (id = expected)
    return (s,h')
  | _ => none

theorem catches_first (p : Subject) (s : Store) :
    catches p 4 (.abrupt (.error (.object 6)),s,afterGetter p) = some (s,afterGetter p) := by
  rw [catches,Objects.get_iff.mp (constructors p).1]; rfl

theorem catches_second (p : Subject) (s : Store) :
    catches p 5 (.abrupt (.error (.object 7)),s,afterBoth p) = some (s,afterBoth p) := by
  rw [catches,Objects.get_iff.mp (constructors p).2]; rfl

def run (p : Subject) (s : Store) : Option (Datum × Store × Heap) := do
  let env ← prepare p
  let (s',h) ← catches p 4 (← first p env s)
  let (s'',h') ← catches p 5 (← second p env s' h)
  return (.undef,s'',h')

theorem preserved {p : Subject} (s : Store) (allowed : Runtime.restricted p.binding = false)
    (fresh : p.missing ≠ p.binding) :
    run p s = some (.undef,s,afterBoth p) := by
  obtain ⟨getter,ref⟩ := evaluated s fresh
  unfold run
  refine Objects.Assign.bind_some_iff.mpr ⟨_,prepared allowed,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,getter,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,catches_first p s,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,ref,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,catches_second p s,rfl⟩

end JsProof.Test262.DynamicArgumentAbrupt
