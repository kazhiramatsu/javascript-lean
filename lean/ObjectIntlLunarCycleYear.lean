import ObjectIntlLunarFieldsChecks
import ObjectIntlLunarFieldsProvider
import ObjectIntlDateCaptureBound
import ObjectDateCallNow

/-!
The Gregorian UTC input is converted to the Chinese calendar before
the ten heavenly stems and twelve earthly branches are selected. This
numeric pattern uses the related Gregorian year. The second permitted
pattern omits that part. The remaining literals are locale data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCycle
open Values (Text)
open Options (ascii)
open NumberSpan (Item refs textValue render)
open TemporalWall (part heap)

def stems : Text := [0x7532,0x4e59,0x4e19,0x4e01,0x620a,0x5df1,0x5e9a,0x8f9b,0x58ec,0x7678]
def branches : Text := [0x5b50,0x4e11,0x5bc5,0x536f,0x8fb0,0x5df3,0x5348,0x672a,0x7533,0x9149,0x620c,0x4ea5]

def name (year : Nat) :=
  ((stems.drop ((year+6)%10)).take 1 ++ (branches.drop ((year+8)%12)).take 1)

def related (y : Nat) := part .shared "relatedYear" (TemporalEra.decimal y)
def rest (y : Nat) := [part .shared "yearName" (name y),part .shared "literal" [0x5e74]]

def chinese (includeYear : Bool) (y : Nat) :=
  if includeYear then related y :: rest y else rest y

def instant : Dates.Parts := {year:=2019,month:=5}
def epoch := DatePrimitive.millis instant
def picked := (LunarFields.lookup .chinese epoch).map LunarFields.Fields.year

def options : Digits.Access.Entries := [("year",.primitive (.text (ascii "numeric")))]

def Received (t : Int) := ∀ slots owner, slots owner Service.dateTime.name = true →
  ∀ codec proto, DateClip.single slots owner (DatePrimitive.ops t codec) proto
    DatePrimitive.heap (.object 0) = some (.normal (t,none),DatePrimitive.heap)

theorem received {n} (valid : (Dates.Epoch.finite n).Valid) : Received n :=
  fun _ _ hit codec proto => DatePrimitive.single hit valid codec proto

structure Fixed : Prop where
  optionsSeen : DateAccess.Visited options
  date : DatePrimitive.Built instant
  hint : Received epoch
  relatedYear : picked = some 2019
  cycle : name 2019 = [0x5df1,0x4ea5]

theorem fixed : Fixed := by
  have made := DatePrimitive.built (p:=instant) (by kernel_rfl)
  exact ⟨DateAccess.visited _,made,received made.valid,by kernel_rfl,by kernel_rfl⟩

end JsProof.Objects.Intl.LunarCycle
