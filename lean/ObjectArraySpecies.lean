import ObjectArrayCallback

/-! ECMA-262 (2025) §10.4.2.3 ArraySpeciesCreate.
The constructor classifier covers ordinary functions with a known realm.
Exotic constructors whose GetFunctionRealm may fail are outside this
interface. IsArray and both property reads can complete abruptly. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySpecies

abbrev RealmId := Nat

def ctorKey : Key := .string ((bytes "constructor").map Char.toNat)
def speciesKey : Key := .symbol 1

inductive Kind where
  | other
  | array (realm : RealmId)
  | constructor
  deriving DecidableEq, Repr, Lean.ToExpr

def Kind.constructible : Kind → Bool
  | .other => false
  | _ => true

structure Ops (S : Type) where
  current : RealmId
  isArray : Heap S → ObjectId → Option (Outcome S Bool)
  get : Heap S → ObjectId → Key → Option (Outcome S Value)
  kind : Heap S → ObjectId → Kind
  fresh : Heap S → Nat → Option (Outcome S ObjectId)
  construct : Heap S → ObjectId → Nat → Option (Outcome S ObjectId)

variable {S : Type}

def skip (ops : Ops S) (h : Heap S) (i : ObjectId) : Bool :=
  match ops.kind h i with
  | .array realm => decide (realm ≠ ops.current)
  | _ => false

def finish (ops : Ops S) (h : Heap S) (n : Nat) : Value → Option (Outcome S ObjectId)
  | .primitive .undef => ops.fresh h n
  | .object i => if (ops.kind h i).constructible then ops.construct h i n else some (.typeError,h)
  | _ => some (.typeError,h)

def normalize : Value → Value
  | .primitive .null => .undef
  | v => v

def lookup (ops : Ops S) (h : Heap S) (n : Nat) (id : ObjectId) : Option (Outcome S ObjectId) :=
  if skip ops h id then ops.fresh h n else
    (ops.get h id speciesKey).bind fun result =>
      Outcome.bind result fun v t => finish ops t n (normalize v)

def via (ops : Ops S) (h : Heap S) (n : Nat) : Value → Option (Outcome S ObjectId)
  | .object ctor => lookup ops h n ctor
  | v => finish ops h n v

def create (ops : Ops S) (h : Heap S) (id : ObjectId) (n : Nat) : Option (Outcome S ObjectId) :=
  (ops.isArray h id).bind fun result =>
    Outcome.bind result fun yes t =>
      if yes then
        (ops.get t id ctorKey).bind fun found => Outcome.bind found fun ctor u => via ops u n ctor
      else ops.fresh t n

variable {ops : Ops S} {h t u : Heap S} {id ctor : ObjectId} {realm n : Nat} {v : Value}

theorem non_array (no : ops.isArray h id = some (.normal false,t)) (n : Nat) :
    create ops h id n = ops.fresh t n := by rw [create,no]; rfl

theorem revoked (bad : ops.isArray h id = some (.typeError,t)) (n : Nat) :
    create ops h id n = some (.typeError,t) := by rw [create,bad]; rfl

theorem poisoned (yes : ops.isArray h id = some (.normal true,t))
    (bad : ops.get t id ctorKey = some (.throwValue v,u)) (n : Nat) :
    create ops h id n = some (.throwValue v,u) := by
  rw [create,yes]
  dsimp only [Option.bind,Outcome.bind]
  rw [ite_eq_left rfl,bad]

theorem selected (yes : ops.isArray h id = some (.normal true,t))
    (found : ops.get t id ctorKey = some (.normal v,u)) (n : Nat) :
    create ops h id n = via ops u n v := by
  rw [create,yes]
  dsimp only [Option.bind,Outcome.bind]
  rw [ite_eq_left rfl,found]

theorem null_ctor (ops : Ops S) (h : Heap S) (n : Nat) :
    via ops h n (.primitive .null) = some (.typeError,h) := rfl

theorem foreign_array (yes : ops.isArray h id = some (.normal true,t))
    (found : ops.get t id ctorKey = some (.normal (.object ctor),u))
    (intrinsic : ops.kind u ctor = .array realm) (different : realm ≠ ops.current) (n : Nat) :
    create ops h id n = ops.fresh u n := by
  have bypass : skip ops u ctor = true := by rw [skip,intrinsic]; exact decide_eq_true different
  rw [selected yes found,via,lookup,ite_eq_left bypass]

theorem species_found (readable : skip ops h ctor = false)
    (found : ops.get h ctor speciesKey = some (.normal v,t)) (n : Nat) :
    via ops h n (.object ctor) = finish ops t n (normalize v) := by
  rw [via,lookup,readable,ite_eq_right Bool.false_ne_true,found]
  rfl

theorem species_poisoned (readable : skip ops h ctor = false)
    (bad : ops.get h ctor speciesKey = some (.throwValue v,t)) (n : Nat) :
    via ops h n (.object ctor) = some (.throwValue v,t) := by
  rw [via,lookup,readable,ite_eq_right Bool.false_ne_true,bad]
  rfl

theorem null_species (readable : skip ops h ctor = false)
    (found : ops.get h ctor speciesKey = some (.normal (.primitive .null),t)) (n : Nat) :
    via ops h n (.object ctor) = ops.fresh t n := by rw [species_found readable found]; rfl

theorem custom_species (readable : skip ops h ctor = false)
    (found : ops.get h ctor speciesKey = some (.normal (.object id),t))
    (good : (ops.kind t id).constructible = true) (n : Nat) :
    via ops h n (.object ctor) = ops.construct t id n := by
  rw [species_found readable found,show normalize (.object id) = .object id from rfl,finish,ite_eq_left good]

theorem invalid_species (readable : skip ops h ctor = false)
    (found : ops.get h ctor speciesKey = some (.normal (.object id),t))
    (bad : (ops.kind t id).constructible = false) (n : Nat) :
    via ops h n (.object ctor) = some (.typeError,t) := by
  rw [species_found readable found,show normalize (.object id) = .object id from rfl,finish,bad]
  rfl

end JsProof.Objects.ArraySpecies
