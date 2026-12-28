import Test262CallActualFrame

/-!
The function's code directly returns its fresh arguments object. Actual expressions are evaluated using the ordinary call dispatcher. A successful comparison uses strict equality of primitive safe numbers or undefined. None of these numbers can be NaN or negative zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActual
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single Collected reference)
open GeneratorMeta (num unpack repack fn ascii key)
open Objects.Arguments (size visible atIndex Binding initial_length initial_index)
open Objects.Assign (indexKey lengthKey)

def value (n : Nat) : Argument (List (ObjectId × Frame)) := single fun h => some (.normal (num n),h)
def values (ns : List Nat) := ns.map num

theorem arguments (h : Store) (ns : List Nat) (pre : List V) :
    Collected h pre (ns.map value) (.normal (pre ++ values ns),h) := by
  induction ns generalizing pre with
  | nil => rw [values,List.map_nil,List.map_nil,List.append_nil]; exact .done
  | cons n ns ih =>
    have more := ih (pre ++ [num n])
    rw [List.append_assoc] at more
    exact .next (vs:=[num n]) rfl more

def operations (strict : Bool) (p : Program) :
    Objects.Invocation.Operations (List (ObjectId × Frame)) where
  realm := ⟨GeneratorMeta.objectProto,fun _ => none,fun s _ _ => s⟩
  get := fun _ _ _ _ => none
  callable := fun _ i => i == functionId
  call h _ _ actual :=
    let (i,t) := enter h ⟨strict,p.arity,actual⟩
    some (.normal (.object i),t)

def functionRef : Action (List (ObjectId × Frame)) Objects.CallSequence.Target :=
  reference (fun h => some (.normal (.object functionId),h)) .undef

def invoke (strict : Bool) (p : Program) (h : Store) (ns : List Nat) :=
  dispatch (operations strict p) h functionRef (ns.map value)

theorem called (strict : Bool) (p : Program) (h : Store) (ns : List Nat) :
    let a := enter h ⟨strict,p.arity,values ns⟩
    invoke strict p h ns = some (.normal (.object a.1),a.2) :=
  Objects.CallSequence.receiver (id:=functionId) (base:=.undef)
    (t:=h) rfl (arguments h ns []) rfl rfl

def blocked : Objects.Calls (List (ObjectId × Frame)) := fun _ _ _ h => (.typeError,h)

def read (h : Store) (id : ObjectId) (k : Key) : Option (V × Store) := do
  let (.normal v,t) ← Objects.get blocked h id k (.object id) 2 | none
  pure (v,t)

theorem read_iff {h id k v t} : read h id k = some (v,t) ↔
    Objects.Get blocked h id k (.object id) 2 (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨ans,w⟩,got,ok⟩ := unpack ok
    cases ans with
    | normal x => cases ok; exact Objects.get_iff.mpr got
    | _ => cases ok
  · intro step
    exact repack (Objects.get_iff.mp step) rfl

def field : Option Nat → Key
  | none => lengthKey
  | some i => indexKey i

def observe (strict : Bool) (p : Program) (h : Store) : Source → Option (V × Store)
  | .functionLength => read h functionId lengthKey
  | .actual ns index => do
    let (.normal (.object i),t) ← invoke strict p h ns | none
    read t i (field index)

theorem observed {strict p h ns index v t} :
    observe strict p h (.actual ns index) = some (v,t) ↔
    let a := enter h ⟨strict,p.arity,values ns⟩
    Objects.Get blocked a.2 a.1 (field index) (.object a.1) 2 (.normal v,t) := by
  rw [observe,called]
  exact read_iff

def expected : Option Nat → V
  | some n => num n
  | none => .undef

def step (strict : Bool) (p : Program) (h : Store) (test : Probe) : Option Store := do
  let (v,t) ← observe strict p h test.source
  if v = expected test.expected then some t else none

def Step (strict : Bool) (p : Program) (h : Store) (test : Probe) (t : Store) :=
  observe strict p h test.source = some (expected test.expected,t)

theorem step_iff {strict p h test t} : step strict p h test = some t ↔ Step strict p h test t := by
  constructor
  · intro ok
    obtain ⟨⟨v,s⟩,read,ok⟩ := unpack ok
    change (if v = expected test.expected then some s else none) = some t at ok
    by_cases same : v = expected test.expected
    · rw [ite_eq_left same] at ok
      cases ok
      rw [same] at read
      exact read
    · rw [ite_eq_right same] at ok
      cases ok
  · intro ok
    exact repack ok (ite_eq_left rfl)

def run (strict : Bool) (p : Program) := ComputedAccess.fold (step strict p) (start p) p.probes

def Runs (strict : Bool) (p : Program) (last : Store) :=
  ComputedAccess.Steps (Step strict p) (start p) p.probes last

theorem run_iff {strict p t} : run strict p = some t ↔ Runs strict p t :=
  ComputedAccess.fold_iff step_iff

theorem each {strict p t test} (ok : Runs strict p t) (member : test ∈ p.probes) :
    ∃ h u, observe strict p h test.source = some (expected test.expected,u) :=
  ComputedAccess.Steps.each ok member

end JsProof.Test262.CallActual
