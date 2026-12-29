import Test262TypedSubDetachRealm
import Test262TypedSubDetachRead
import ObjectExoticPrimitive

/-!
Create the actual end-value object in the species heap. Its first
successful numeric conversion changes capacity before species lookup.
The offset calculation still uses the start clipped to the saved length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Prepared)
open TypedArrays.Species (Arguments number Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh fresh_length)

def inert : Calls State := fun _ _ _ h => (.typeError,h)

def methods (n : Nat) : Conversion.Operations State where
  get h i k := Objects.get inert h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object valueId)
  call h f this args := if f = .object valueId ∧ this = .object argument ∧ args = [] then
    some (.normal (number n),detach h) else none

def Converted (n : Nat) :=
  Conversion.Exotic.Converts (methods n) Symbols.Constant.toPrimitive.id initial (some .number)
    (.object argument) (.normal (number n),detach initial)

theorem coerced (n : Nat) : Converted n := by
  have sym : (methods n).get initial argument (.symbol Symbols.Constant.toPrimitive.id) =
      some (.normal .undef,initial) := rfl
  have fn : (methods n).get initial argument Conversion.valueOfKey =
      some (.normal (.object valueId),initial) := rfl
  have call : (methods n).call initial (.object valueId) (.object argument) [] =
      some (.normal (number n),detach initial) := rfl
  exact Conversion.Exotic.FromObject.fallback sym rfl (.immediate (.called fn rfl call))

def ops (n : Nat) : TypedArrays.Ranges.Ops State where
  check _ := none
  scalar _ _ := none
  number h v := do
    let (.normal (.primitive (.number x)),t) ←
      Conversion.Exotic.run (methods n) Symbols.Constant.toPrimitive.id h (some .number) v | none
    return (.normal x,t)

def request (p : Program) : TypedArrays.Window.Request :=
  ⟨.subarray,number p.first,.object argument⟩

def window (p : Program) : Span := ⟨min 1 p.first,min 1 p.last,false⟩

def small (p : Program) := p.first ≤ 128 ∧ p.last ≤ 128

theorem called (n : Nat) : (ops n).number initial (.object argument) =
    some (.normal (.ofNat n),detach initial) := by
  unfold ops
  dsimp only
  rw [Conversion.Exotic.run_iff.mpr (coerced n)]
  rfl

theorem cut (n : Nat) (ok : n ≤ 128) :
    ArrayEdit.relative 1 (ArraySearch.truncate (.ofNat n)) = min 1 n := by
  rw [ArraySearch.trunc_nat (Nat.le_trans ok (by decide))]
  rfl

theorem stopped (n : Nat) (ok : n ≤ 128) :
    TypedArrays.Ranges.endAt (ops n) 1 initial (.object argument) =
      some (.normal (min 1 n),detach initial) := by
  dsimp only [TypedArrays.Ranges.endAt]
  rw [called]
  exact congrArg (fun i => some (Objects.Completion.normal i,detach initial)) (cut n ok)

theorem prepared {p : Program} (ok : small p) (e : Element) :
    Prepared (ops p.last) (sample e) (request p) initial
      (.normal (window p),detach initial) := by
  refine .convert (TypedArrays.Window.ordinary_length .subarray (length_one _))
    ?_
  have first : (ops p.last).number initial (number p.first) =
      some (.normal (.ofNat p.first),initial) := rfl
  refine .normal first (.normal (stopped _ ok.2) ?_)
  rw [cut _ ok.1]
  rfl

def arguments (p : Program) (e : Element) : Arguments :=
  .region sourceBuffer ((1 + min 1 p.first)*e.bytes) (some (min 1 p.last - min 1 p.first))

theorem arguments_eq (p : Program) (e : Element) :
    (window p).arguments (sample e).view .subarray = arguments p e := by
  unfold arguments
  rw [Nat.add_mul,Nat.one_mul]
  rfl
end JsProof.Test262.TypedSubDetach
