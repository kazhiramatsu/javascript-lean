import Test262Species
import Test262ConcatRealm

/-! A common array-edit adapter for the ArraySpeciesCreate realm.
Strict writes and deletion use the existing EditScripts data operations.
Only empty Proxy handlers are represented. Forwarding for writes is
restricted to data slots, where no user receiver call can intervene.
Primitive conversions use the existing array callback conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEdits
open Objects

abbrev Realm := SpeciesScripts.Realm
abbrev State := SpeciesScripts.State
abbrev V := Objects.Value

def project (h : Realm) : SearchEffects.Realm :=
  ⟨h.nodes,{base := {names := h.extra.names,arrays := h.extra.arrays}}⟩

def restore (h : Realm) (effect : Outcome SearchEffects.State Unit) :
    Option (Outcome State Unit) :=
  let t : Realm := {h with nodes := effect.2.nodes}
  match effect.1 with
  | .normal () => some (.normal (),t)
  | .typeError => some (.typeError,t)
  | .throwValue (.object i) =>
    if SearchEffects.matchesError effect.2 .rangeError (.throwValue (.object i)) then
      some (.throwValue (.object i),{t with extra :=
        {t.extra with errors := (i,.range) :: t.extra.errors}})
    else none
  | _ => none

abbrev Change := SearchEffects.Realm → ObjectId → Option (Outcome SearchEffects.State Unit)

def mutate (h : Realm) (id : ObjectId) (action : Change) : Option (Outcome State Unit) := do
  match ← SpeciesScripts.resolve h id with
  | none => return (.typeError,h)
  | some i => restore h (← action (project h) i)

def put (h : Realm) (id : ObjectId) (k : Key) (v : V) :=
  mutate h id fun t i => EditScripts.put t i k v

def erase (h : Realm) (id : ObjectId) (k : Key) :=
  mutate h id fun t i => EditScripts.erase t i k

def convert (h : Realm) (v : V) : Option (Outcome State ArraySearch.Offset) := do
  if let .object _ := v then none
  let (out,_) ← CallbackScripts.offset (project h) v
  match out with
  | .normal n => return (.normal n,h)
  | .typeError => return (.typeError,h)
  | _ => none

def rangeError (h : Realm) : V × Realm :=
  let (i,t) := h.allocate SpeciesScripts.plainObject
  (.object i,{t with extra := {t.extra with errors := (i,.range) :: t.extra.errors}})

def edit (ops : ArraySpecies.Ops State) : ArrayEdit.Ops State :=
  { base := {SpeciesScripts.base with convert := convert}
    allocate := ArraySpecies.create ops
    create := SpeciesScripts.define
    put := put
    erase := erase }

def concat (ops : ArraySpecies.Ops State) : ArrayConcat.Ops State :=
  { range := ⟨edit ops,SpeciesScripts.freshArray,rangeError⟩
    spreadSymbol := ConcatScripts.ops.spreadSymbol
    isArray := SpeciesScripts.isArray }

variable {h t : Realm} {i j : ObjectId} {action : Change} {u : SearchEffects.Realm}
  {ops : ArraySpecies.Ops State} {n : Nat} {out : Outcome State ObjectId}

theorem projection (h : Realm) (i : ObjectId) :
    (project h).node i = h.node i ∧ (project h).extra.base.names = h.extra.names ∧
      (project h).extra.base.arrays = h.extra.arrays := ⟨rfl,rfl,rfl⟩

theorem restored_range (h : Realm) :
    restore h (SearchEffects.raised (project h) .rangeError) =
      some (SpeciesScripts.raises h .range) := by
  have eq : (h.nodes.length == h.nodes.length) = true := Nat.beq_refl _
  change (if (([(h.nodes.length,SearchEffects.Fault.rangeError)].find? fun x =>
      x.1 == h.nodes.length).any (fun x => x.2 == .rangeError)) then _ else _) = _
  rw [List.find?_cons]
  dsimp only
  rw [eq]
  rfl

theorem revoked (off : SpeciesScripts.resolve h i = some none) (action : Change) :
    mutate h i action = some (.typeError,h) := by rw [mutate,off]; rfl

theorem forwarded (alive : SpeciesScripts.resolve h i = some (some j)) (action : Change) :
    mutate h i action = (action (project h) j).bind (restore h) := by
  rw [mutate,alive]
  rfl

theorem keeps_state (alive : SpeciesScripts.resolve h i = some (some j))
    (done : action (project h) j = some (.normal (),u)) :
    mutate h i action = some (.normal (),{h with nodes := u.nodes}) := by
  rw [forwarded alive,done]
  rfl

theorem retains_failure (alive : SpeciesScripts.resolve h i = some (some j))
    (failed : action (project h) j = some (.typeError,u)) :
    mutate h i action = some (.typeError,{h with nodes := u.nodes}) := by
  rw [forwarded alive,failed]
  rfl

theorem skip_user_coercion (h : Realm) (i : ObjectId) : convert h (.object i) = none := rfl

theorem undefined_zero (h : Realm) : convert h .undef = some (.normal (.natural 0),h) := rfl

theorem creates : (edit ops).allocate h i n = some out ↔ ArraySpecies.Creates ops h i n out :=
  ArraySpecies.create_iff

theorem same_symbols (ops : ArraySpecies.Ops State) :
    Key.symbol (concat ops).spreadSymbol = ConcatScripts.spreadKey ∧
    ArraySpecies.speciesKey = ConcatScripts.speciesKey ∧
    Key.symbol (concat ops).spreadSymbol ≠ ArraySpecies.speciesKey := ⟨rfl,rfl,by change Key.symbol 0 ≠ Key.symbol 1; decide⟩

end JsProof.Test262.SpeciesEdits
