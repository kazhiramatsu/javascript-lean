import Test262RegExpTextCollectRealm
import ObjectArraySpeciesTrace

/-! Known array identities are supplied by the immediately preceding
Array.from or map derivation. ArraySpecies models the well-known key
with its own symbol number. Relocate that one abstract key at its
lookup boundary to keep the shared symbol identities intact. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open Objects.Iteration
open StringScripts (World State getter)

def brand (ids : List ObjectId) (h : World) (i : ObjectId) : Option (Outcome State Bool) :=
  if ids.contains i then some (.normal true,h) else none

def symbolGetter : Calls State := fun f self args h =>
  if f = speciesId ∧ args = [] then (.normal self,h) else getter f self args h

def translate (k : Key) := if k = ArraySpecies.speciesKey then speciesKey else k

def readSpecies (h : World) (i : ObjectId) (k : Key) :=
  Objects.get symbolGetter h i (translate k) (.object i) 4

theorem constructor_key : translate ArraySpecies.ctorKey = ArraySpecies.ctorKey := rfl

theorem species_key : translate ArraySpecies.speciesKey = speciesKey := rfl

theorem species_read (ok : readSpecies h i ArraySpecies.speciesKey = some out) :
    Get symbolGetter h i speciesKey (.object i) 4 out := get_iff.mpr ok

def fresh (h : World) (n : Nat) := ArrayFrom.arrayTarget arrayProto h (some n)

def species (ids : List ObjectId) : ArraySpecies.Ops State where
  current := 0
  isArray := brand ids
  get := readSpecies
  kind _ i := if i = arrayId then .array 0 else .other
  fresh := fresh
  construct h i n := if i = arrayId then fresh h n else none

theorem allocation (ok : ArraySpecies.create (species ids) h i n = some out) :
    ArraySpecies.Creates (species ids) h i n out ∧ ids.contains i = true := by
  refine ⟨ArraySpecies.create_iff.mp ok,?_⟩
  cases mem : ids.contains i with
  | true => rfl
  | false =>
    have miss : (species ids).isArray h i = none := by rw [species];dsimp only [brand];rw [mem];rfl
    rw [ArraySpecies.create,miss] at ok
    cases ok

def searchOps : ArraySearch.Ops State :=
  ArraySearch.ordinary getter (fun _ _ => none) fun h v =>
    match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

end JsProof.Test262.RegExpTextCollect
