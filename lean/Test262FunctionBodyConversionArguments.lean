import Test262DynamicFunctionCreate
import ObjectExoticPrimitive
import Test262FunctionProxyMetadata

/-! Parameter strings are evaluated first, including invalid formal-parameter syntax. The body object is already present when the ordered string conversions begin. -/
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

def parameter (s : Text) : Item := .primitive (.literal (.text s))
def raised (v : Scalar) : Item := .custom (.raise v)
def literal (i : Item) : Argument := ⟨.constant i,[]⟩

def builder (form : Form) (ps : List Text) (v : Scalar) : Builder :=
  ⟨form,((ps.map parameter) ++ [raised v]).map literal⟩

def after (t : Trace) (v : Scalar) := {t with calls:=.raise v :: t.calls}

theorem all_arguments (t : Trace) (xs : List Item) :
    Ordered argument t (xs.map literal) (.ok xs,t) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih => exact .next (v:=x) rfl ih

theorem parameters (t : Trace) (ps : List Text) :
    Ordered toText t (ps.map parameter) (.ok ps,t) := by
  induction ps with
  | nil => exact .done
  | cons x xs ih => exact .next (v:=x) rfl ih

theorem failed (t : Trace) (v : Scalar) (form : Form) (ps : List Text) :
    Prepared argument toText t (builder form ps v).args (.abrupt v,after t v) :=
  .coercion (all_arguments t _) ((parameters t ps).append_failure (x:=raised v) rfl [])

end JsProof.Test262.FunctionBodyConversion
