import Test262TypedPowerLimitNumbers
import Test262ArrayCopyRealm

/-!
Parse an expression statement or a RangeError assertion. A fresh array
literal supplies the length on every call. Retain both unary signs and
binary64 adjustment around implementation-approximated powers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayWithLimits
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take number Reader)
open ArrayPrepare.Read (raises)
open IteratorCells (Memory literal plain Elements)
open IteratorCells.Id (source arrayProto)
open TypedPowerLimit (Index target answer)
open ArraySearch (truncate toLength)
open Objects.Compound.Power (Engine ExactAt)

abbrev Tokens := Lex.Tokens
def lexAll := TypedPowerLimit.lexAll

structure Call where
  xs : Elements
  idx : Index
  value : Number
  throws : Bool
  deriving Repr, Lean.ToExpr

abbrev Program := List Call

def readCall : Reader Call := fun t => do
  let (throws,t) := match take (raises "RangeError") t with
    | some u => (true,u)
    | none => (false,t)
  let (xs,t) ← IteratorCells.Read.array t
  let (idx,t) ← TypedPowerLimit.Read.index (← take [.dot,.word "with",.lp] t)
  let (v,t) ← number (← take [.comma] t)
  let t ← take [.rp,.semi] t
  let t ← if throws then take [.rc,.rp,.semi] t else some t
  return (⟨xs,idx,v,throws⟩,t)

def repeatCalls : Nat → Tokens → Option Program
  | _, [] => some []
  | 0, _ => none
  | n+1, t => do
    let (c,t) ← readCall t
    return c :: (← repeatCalls n t)

def parse := repeatCalls 12
end JsProof.Test262.ArrayWithLimits
