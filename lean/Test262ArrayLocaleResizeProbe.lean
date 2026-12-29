import ObjectArrayLocale
import Test262TypedLocaleResizeProbe
import Test262ArrayJoinGrowthBorrow

/-!
Borrowing the method replaces the preflight brand check by the ordinary
length accessor. Use the old size for iteration and the current bytes for
each later Get. Counting only non-nullish calls determines the physical
buffer seen on the next iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedLocaleResize (Cell Expected Hook Command)
open Resizable (Block)
open ArrayJoin (Picks render)
open TypedLocaleResize (Locale Agrees Plan frame value advance small written plain result
  checkCells expected ExpectedResult get_at text_at joined)
open IteratorResizeCallback (emitted)

def ops (p : Plan) (e : Element) (le : Bool) (b : Block)
    (locale : Locale) : TypedArrays.Locale.Ops Nat :=
  let parent := TypedLocaleResize.ops p e le b locale
  {parent with base := {parent.base with
    get := fun h i k =>
      if k = Assign.lengthKey then
        if i = owner ∧ h.extra = 0 then
          some (.normal (ArrayJoinGrowth.lengthValue (p.region.record e b)),h)
        else none
      else parent.base.get h i k
    convert := fun h v => match v with
      | .primitive (.number x) => some (.normal (ArraySearch.truncate x),h)
      | _ => none }}

variable {p : Plan} {e : Element} {le : Bool} {b : Block}
  {i seen n : Nat} {x : Cell} {xs : Expected} {locale : Locale}

theorem measured (length : (p.region.record e b).length.getD 0 = n) (bound : n ≤ 8)
    (args : List V) :
    ArrayJoin.measure ((ops p e le b locale).adapt args) (frame 0) owner =
      some (.normal n,frame 0) := by
  have got : (ops p e le b locale).base.get (frame 0) owner Assign.lengthKey =
      some (.normal (TypedArrayBrands.number n),frame 0) := by
    unfold ops
    dsimp only
    rw [ite_eq_left rfl,ite_eq_left (show owner = owner ∧ (frame 0).extra = 0 from ⟨rfl,rfl⟩),
      ArrayJoinGrowth.lengthValue,length]
  rw [ArrayJoin.length_read (ops:=(ops p e le b locale).adapt args) got]
  change some (Objects.Completion.normal (ArraySearch.toLength
    (ArraySearch.truncate (.ofNat n))),frame 0) = _
  rw [ArraySearch.length_nat (Nat.le_trans bound (by decide))]

theorem fetch (image : Image e le p.initial b) (ready : p.ready) (size : i < 8)
    (eq : TypedLocaleResize.inspect p i seen = x) :
    (ops p e le b locale).base.get (frame seen) owner (Assign.indexKey i) =
      some (.normal (value (format e).big x),frame seen) := by
  unfold ops
  dsimp only
  rw [ite_eq_right (Arrays.indexKey_not_length (Nat.lt_of_lt_of_le size (by decide)))]
  exact get_at image ready size eq

theorem picks (image : Image e le p.initial b) (ready : p.ready) (agrees : Agrees locale)
    (ok : checkCells p i seen xs = true) (args : List V) :
    Picks ((ops p e le b locale).adapt args) owner (frame seen) i
      (xs.map plain) (frame (written seen xs)) := by
  induction xs generalizing i seen with
  | nil => exact .done
  | cons x rest ih =>
    rw [checkCells,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨size,atCell⟩,within⟩,next⟩ := ok
    exact .more (v:=value (format e).big x) (t:=frame seen) (u:=frame (advance seen x))
      (fetch (locale:=locale) image ready (of_decide_eq_true size) (of_decide_eq_true atCell))
      (text_at (e:=e) (p:=p) (le:=le) (b:=b) agrees within args seen) (ih next)
end JsProof.Test262.ArrayLocaleResize
