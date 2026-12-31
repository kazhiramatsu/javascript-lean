import Test262FunctionNativeSpellingsGrammar

/-! The helper uses empty string addition, so use the default hint.
Object.prototype.valueOf returns the receiver. The next inherited method
supplies its native text. The named test uses the method directly. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNativeSpellings
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open JsProof.Test262.AsyncNative (Receiver Obj stringify)

inductive Event where
  | valueOf | native
  deriving Repr, DecidableEq

def data (f : ObjectId) := Descriptor.data (.object f) true false true

def projection (rev : List Event) : Heap (List Event) :=
  ⟨[{properties:=[(Conversion.valueOfKey,data 3)]},
    {prototype:=some 0,properties:=[(Conversion.toStringKey,data 4)]},
    {prototype:=some 1},{prototype:=some 1},{prototype:=some 1}],rev⟩

def noCall : Calls (List Event) := fun _ _ _ h => (.typeError,h)

def ops (s : Text) : Conversion.Operations (List Event) where
  get h i k := Objects.get noCall h i k (.object i) 4
  callable _ v := decide (v = .object 3 ∨ v = .object 4)
  call h f self args := do
    guard (self = .object 2 ∧ args = [])
    if f = .object 3 then
      return (.normal self,{h with extra:=.valueOf::h.extra})
    guard (f = .object 4)
    return (.normal (.primitive (.text s)),{h with extra:=.native::h.extra})

def Appended (s : Text) :=
  Conversion.Exotic.Converts (ops s) Symbols.Constant.toPrimitive.id (projection []) none
    (.object 2) (.normal (.primitive (.text s)),projection [.native,.valueOf]) ∧
  ([] : Text) ++ s = s

theorem appended (s : Text) : Appended s :=
  ⟨Conversion.Exotic.run_iff.mp (by rfl'),rfl⟩

def Direct (s : Text) :=
  Get noCall (projection []) 2 Conversion.toStringKey (.object 2) 4
    (.normal (.object 4),projection []) ∧
  (ops s).call (projection []) (.object 4) (.object 2) [] =
    some (.normal (.primitive (.text s)),projection [.native])

theorem direct (s : Text) : Direct s := ⟨get_iff.mpr rfl,rfl⟩

end JsProof.Test262.FunctionNativeSpellings
