import Test262ArrayReserveRealm

/-!
All seven methods share a materialized source heap and the same length
read. ArraySpeciesCreate may use a plain creation or Construct on the
original Array. Captured length and requested output length are distinct.
No suffix operations are assumed to succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayReserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey)
open ArraySearch (truncate toLength limit)
open ArraySpecies (ctorKey speciesKey)
open Reservation (Fault)
set_option exponentiation.threshold 4096

def fresh (h : Memory) (n : Nat) : Option (Outcome Locals Nat) :=
  let u := mark h (.fresh n)
  if n ≤ Arrays.maxLength then
    let (i,t) := u.allocate (Arrays.build (some proto) n [])
    some (.normal i,t)
  else some (raiseError rangeProto u)

def construct (h : Memory) (f n : Nat) : Option (Outcome Locals Nat) :=
  if f = ctor then
    let u := mark h (.construct n)
    match Arrays.construct (some proto) [num n] with
    | none => some (raiseError rangeProto u)
    | some o =>
      let (i,t) := u.allocate o
      some (.normal i,t)
  else none

theorem direct {n : Nat} (h : Memory) (bad : Arrays.maxLength < n) :
    fresh h n = some (raiseError rangeProto (mark h (.fresh n))) := by
  rw [fresh];dsimp only;rw [ite_eq_right (Nat.not_le_of_lt bad)]

theorem intrinsic {n : Nat} (h : Memory) (bad : Arrays.maxLength < n)
    (small : n ≤ ArraySearch.limit) :
    construct h ctor n = some (raiseError rangeProto (mark h (.construct n))) := by
  have failed : Arrays.construct (some proto) [num n] = none :=
    (Reservation.invalid_length bad (Nat.le_trans small (by decide)) _).run
  rw [construct,ite_eq_left (Eq.refl ctor)]
  dsimp only
  rw [failed]

def isArray (h : Memory) (i : Nat) : Option (Outcome Locals Bool) :=
  match links.link h i with
  | .ordinary => some (.normal (decide (i = target)),h)
  | .live j _ => some (.normal (decide (j = target)),h)
  | .revoked => some (.typeError,h)

def species : ArraySpecies.Ops Locals where
  current := 0
  isArray := isArray
  get := read
  kind := fun _ i => if i = ctor then .array 0 else .other
  fresh := fresh
  construct := construct

def convert (h : Memory) : V → Option (Outcome Locals ArraySearch.Offset)
  | .primitive .undef => some (.normal (.natural 0),h)
  | .primitive (.number x) => some (.normal (truncate x),h)
  | _ => none

def ops : ArraySearch.Ops Locals where
  box := fun _ _ => none
  get := read
  has := fun _ _ _ => none
  convert := convert

def edits : ArrayEdit.Ops Locals where
  base := ops
  allocate := ArraySpecies.create species
  create := fun _ _ _ _ => none
  put := fun _ _ _ _ => none
  erase := fun _ _ _ => none

def copies : ArrayRange.Ops Locals where
  edit := edits
  fresh := fresh
  rangeError := exception rangeProto

def callbacks : ArrayCallback.Ops Locals where
  base := ops
  callable := fun _ v => decide (v = .object callback)
  invoke := fun h a => match a.callback with
    | .object f => some (invoke f a.thisArg a.args h)
    | _ => none
  allocate := ArraySpecies.create species
  create := fun _ _ _ _ => none

-- A callable comparison is selected. The key function deliberately
-- refuses a later element because no sorting suffix is in this profile.
def sorting : ArraySort.Ops Locals where
  range := copies
  comparison := fun _ v => if v = .undef then some (some (fun _ => none)) else none

def hooks : Reservation.Hooks Locals := ⟨callbacks,edits,copies,sorting⟩

def request : Method → Reservation.Request
  | .map => .callback ⟨.map,.object src,.object callback,none⟩
  | .slice => .edit ⟨.cut .slice,.object src,[]⟩
  | .splice => .edit ⟨.cut .splice,.object src,[num 0]⟩
  | .replace => .copy ⟨.withIndex,.object src,[num 0,num 0]⟩
  | .toReversed => .copy ⟨.toReversed,.object src,[]⟩
  | .toSpliced b => .copy ⟨.toSpliced,.object src,if b then [num 0,num 0,num 1] else [num 0,num 0]⟩
  | .toSorted => .sort ⟨.toSorted,.object src,.undef⟩

theorem no_proxy {h : Memory} (form : h.extra.form ≠ .proxy) {n : Nat}
    (bad : Arrays.maxLength < n) :
    ArraySpecies.Creates species h src n (raiseError rangeProto (mark h (.fresh n))) := by
  have ordinary : links.link h src = .ordinary := by
    change (if src = src ∧ h.extra.form = .proxy then _ else _) = _
    rw [ite_eq_right (fun c => form c.2)]
  have test : species.isArray h src = some (.normal false,h) := by
    change isArray _ _ = _
    rw [isArray,ordinary];rfl
  rw [← ArraySpecies.create_iff,ArraySpecies.non_array test]
  exact direct h bad

theorem proxy {h t u : Memory} {n : Nat} (form : h.extra.form = .proxy)
    (found : read h src ctorKey = some (.normal (.object ctor),t))
    (chosen : read t ctor speciesKey = some (.normal (.object ctor),u))
    (bad : Arrays.maxLength < n) (small : n ≤ ArraySearch.limit) :
    ArraySpecies.Creates species h src n (raiseError rangeProto (mark u (.construct n))) := by
  have live : links.link h src = .live target handler := by
    change (if src = src ∧ h.extra.form = .proxy then _ else _) = _
    rw [ite_eq_left ⟨rfl,form⟩]
  have test : species.isArray h src = some (.normal true,h) := by
    change isArray _ _ = _
    rw [isArray,live];rfl
  rw [← ArraySpecies.create_iff,ArraySpecies.selected test found]
  rw [ArraySpecies.custom_species (id:=ctor) (t:=u) rfl chosen rfl]
  exact intrinsic u bad small
end JsProof.Test262.ArrayReserve
