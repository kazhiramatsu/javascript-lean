import Test262FunctionBodyConversionHost

/-! The object literal has one own method. An absent well-known symbol selects ordinary string-hint conversion. The original receiver and the empty argument list reach the throw statement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBodyConversion
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def object (t : Trace) : Heap Trace :=
  ⟨[{}, {prototype:=some 0},
      {prototype:=some 0,properties:=[(Conversion.toStringKey,.fresh (.object 1))]}],t⟩

def operations (v : Scalar) : Conversion.Operations Trace where
  get h i k := Objects.get FunctionProxyMetadata.noCall h i k (.object i) 4
  callable _ f := decide (f = (.object 1))
  call h f self args := do
    guard (f = (.object 1) ∧ self = (.object 2) ∧ args = [])
    return (.throwValue (.primitive v.value),{h with extra:=after h.extra v})

def symbol := Symbols.Constant.toPrimitive.id

def Aborted (t : Trace) (v : Scalar) :=
  let out : Outcome Trace V := (.throwValue (.primitive v.value),object (after t v))
  Get FunctionProxyMetadata.noCall (object t) 2 (.symbol symbol) (.object 2) 4
    (.normal .undef,object t) ∧
  Get FunctionProxyMetadata.noCall (object t) 2 Conversion.toStringKey (.object 2) 4
    (.normal (.object 1),object t) ∧
  Conversion.Ordinary (operations v) (object t) 2 .string out ∧
  Conversion.Exotic.Converts (operations v) symbol (object t) (some .string) (.object 2) out

theorem aborted (t : Trace) (v : Scalar) : Aborted t v :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,Conversion.ordinary_iff.mp (by rfl'),
    Conversion.Exotic.run_iff.mp (by rfl')⟩

end JsProof.Test262.FunctionBodyConversion
