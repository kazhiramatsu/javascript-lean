import Test262ModuleNamespaceWorld

/-!
ECMA-262 §§10.1.9.2, 13.3.7 and 15.7. Distinguish an assignment
to the namespace itself from a super assignment with that receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

-- GetSuperBase and the actual this value are different. The prototype
-- chain searched here contains the admitted setter (if present) and
-- ordinary writable data properties. The inherited __proto__ accessor
-- is excluded when the class is admitted.
def methodFor (b : Base) (key : String) : Option Setter := do
  let setter ← b.setter
  guard (setter.key == key)
  return setter

-- The data branch queries the receiver's own descriptor. Only after
-- that query succeeds can it attempt the appropriate definition.
def receiverWrite (db : Modules.Table) (s : Env) (m key : String) (value : V) :
    Option (Outcome Bool) :=
  chain (own db s m (.name key)) fun current =>
    match current with
    | none => defineProperty db s m (.name key)
        { value := some value, writable := some true, configurable := some true, enumerable := some true }
    | some d =>
      if d.writable then defineProperty db s m (.name key) { value := some value }
      else yes false

abbrev Construction := Option (Outcome V × Env)

def viaSuper (db : Modules.Table) (s : Env) (m : String) (b : Base) (key : String)
    (value : V) : Construction := do
  match methodFor b key with
  | some setter =>
    let rhs := if setter.useReceiver then V.space m else value
    match ← setValue s ⟨b.location.owner,setter.destination⟩ rhs with
    | (.raised e,after) => return (.error e,after)
    | (.value _,after) => return (.ok (.space m),after)
  | none =>
    match ← receiverWrite db s m key value with
    | .error e => return (.error e,s)
    | .ok false => return (.error .typeError,s)
    | .ok true => return (.ok (.space m),s)

def bodyAt (loc : Location) : List (Location × Constructor) → Option Constructor
  | [] => none
  | (k,v)::rest => if loc = k then some v else bodyAt loc rest

def constructorAt (s : World) (owner x : String) : Option Constructor := do
  let .ok (.plain (.callable loc _ (.classDecl ..))) ← localValue s owner x | none
  bodyAt loc s.constructors

def install (s : World) (owner x : String) (ctor : Constructor) : Option World := do
  let loc : Location := ⟨owner,x⟩
  let next ← initializeValue s.locals loc (.callable loc x (.classDecl none none))
  return {s with locals := next, constructors := (loc,ctor) :: s.constructors}

def extend (s : World) (owner x parent key : String) (value : Datum) : Option World := do
  let .base b ← constructorAt s owner parent | none
  install s owner x (.derived b key value)

-- super() runs the captured parent constructor. Its object-valued
-- return becomes the derived constructor's receiver. The returned
-- namespace is looked up at construction, even if a binding changed.
def construct (db : Modules.Table) (s : World) (owner x : String) : Construction := do
  let .derived b key rhs ← constructorAt s owner x | none
  match ← localValue s b.location.owner b.receiver with
  | .error e => return (.error e,s.locals)
  | .ok (.plain (.space m)) => viaSuper db s.locals m b key (.scalar rhs)
  | _ => none

def matchesExpected : Option Runtime.Error → Outcome V → Bool
  | some e,.error actual => e == actual
  | none,.ok _ => true
  | _,_ => false

def newExpression (db : Modules.Table) (owner : String) (s : World) (x : String)
    (expected : Option Runtime.Error) : Option World := do
  let (out,next) ← construct db s owner x
  guard (matchesExpected expected out)
  return { s with locals := next, checks := s.checks + (if expected.isSome then 1 else 0) }

theorem via_data_uninitialized {db s m b key}
    (ordinary : methodFor b key = none)
    (uninit : own db s m (.name key) = abrupt .reference) (v : V) :
    viaSuper db s m b key v = some (.error .reference,s) := by
  unfold viaSuper
  rw [ordinary]
  change (receiverWrite db s m key v >>= _) = _
  unfold receiverWrite
  rw [uninit]
  rfl

-- No premise about the namespace's exports or binding state appears
-- in the setter rule. This holds even if the export is in its TDZ.
theorem via_accessor {db s m b key setter v old}
    (found : methodFor b key = some setter)
    (writable : slot ⟨b.location.owner,setter.destination⟩ s = some (.direct true (some old))) :
    viaSuper db s m b key v =
      some (.ok (.space m),put s ⟨b.location.owner,setter.destination⟩
        (.direct true (some (if setter.useReceiver then V.space m else v)))) := by
  unfold viaSuper
  rw [found]
  dsimp only
  unfold setValue
  rw [writable]
  rfl

theorem captured_parent {s owner x parent key value after}
    (h : extend s owner x parent key value = some after) :
    ∃ b, constructorAt s owner parent = some (.base b) ∧
      bodyAt ⟨owner,x⟩ after.constructors = some (.derived b key value) := by
  unfold extend at h
  cases p : constructorAt s owner parent with
  | none => rw [p] at h; cases h
  | some ctor =>
    rw [p] at h
    cases ctor with
    | derived => cases h
    | base b =>
      change install s owner x (.derived b key value) = _ at h
      unfold install at h
      dsimp only at h
      obtain ⟨_,_,result⟩ := Objects.Assign.bind_some_iff.mp h
      cases result
      refine ⟨b,rfl,?_⟩
      simp only [bodyAt,ite_true]

end JsProof.Test262.ModuleNamespace
