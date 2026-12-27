import Test262PromiseTailSyntax

/-!
Actual ordinary getter dispatch. The subclass accessor ignores its this and returns the base constructor. Constructor identity and species selection are distinct reads. Static and instance prototype chains are separate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
open AsyncPromiseFinally (Constructor)
open Objects (ObjectId Object Descriptor)

-- Nodes 0 and 1 represent the immutable prototype links of instances.
-- Every promise id still has its own family and ledger entry in the core.
def layout : List Object :=
  [ {prototype := some 2}, {prototype := some 4},
    {prototype := some 6, properties := [(PromiseLift.ctorKey, PromiseLift.methodDesc 3)]},
    {properties := [(PromiseLift.speciesKey,.accessor (some 7) none false true)]},
    {prototype := some 2, properties := [(PromiseLift.ctorKey, PromiseLift.methodDesc 5)]},
    {prototype := some 3, properties := [(PromiseLift.speciesKey,.accessor (some 8) none false true)]},
    {}, {}, {} ]

def exampleNode : Constructor → Option ObjectId
  | .native => some 0
  | .subclass => some 1
  | .counted => none

def instanceOf (family : Constructor) (derived : Bool) : Option Bool := do
  let i ← exampleNode family
  GeneratorMeta.ancestor ⟨layout,()⟩ (if derived then 4 else 2) i 5

def readSpecies : Objects.Calls (List ObjectId) := fun fn receiver _ heap =>
  match receiver with
  | .object id =>
    let t := {heap with extra := heap.extra ++ [id]}
    if fn == 7 then (.normal receiver,t)
    else if fn == 8 then (.normal (.object 3),t)
    else (.typeError,t)
  | _ => (.typeError,heap)

def asFamily : Objects.Value → Option Constructor
  | .object 3 => some .native
  | .object 5 => some .subclass
  | _ => none

def owner (family : Constructor) : Option ObjectId := do
  let id ← exampleNode family
  let (.normal (.object c),_) ← Objects.get readSpecies ⟨layout,[]⟩ id PromiseLift.ctorKey (.object id) 4
    | none
  return c

def species (family : Constructor) : Option (ObjectId × Constructor) := do
  let id ← owner family
  let (.normal result,t) ← Objects.get readSpecies ⟨layout,[]⟩ id PromiseLift.speciesKey (.object id) 4
    | none
  let [receiver] := t.extra | none
  return (receiver,← asFamily result)

theorem native_species : owner .native = some 3 ∧ species .native = some (3,.native) ∧
    instanceOf .native false = some true ∧ instanceOf .native true = some false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem derived_species : owner .subclass = some 5 ∧ species .subclass = some (5,.native) ∧
    instanceOf .subclass false = some true ∧ instanceOf .subclass true = some true :=
  ⟨rfl,rfl,rfl,rfl⟩

def lookupSpecies (s : State) (id : Nat) : Option (Constructor × State) := do
  let family ← s.core.constructorOf id
  let (receiver,chosen) ← species family
  return (chosen,{s with visits := s.visits ++ [⟨id,receiver,chosen⟩]})

theorem lookup_result {s t : State} {id : Nat} {c : Constructor}
    (h : lookupSpecies s id = some (c,t)) :
    c = .native ∧ t.core = s.core ∧
    ∃ family receiver, s.core.constructorOf id = some family ∧ owner family = some receiver ∧
      t.visits = s.visits ++ [⟨id,receiver,.native⟩] := by
  unfold lookupSpecies at h
  obtain ⟨family,get,h⟩ := Async.bind_some h
  cases family with
  | counted => cases h
  | native => rw [native_species.2.1] at h; cases h; exact ⟨rfl,rfl,_,3,get,rfl,rfl⟩
  | subclass => rw [derived_species.2.1] at h; cases h; exact ⟨rfl,rfl,_,5,get,rfl,rfl⟩

end JsProof.Test262.PromiseTail
