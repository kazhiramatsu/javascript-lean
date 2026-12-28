import Test262CallBaseReference
import Test262AsyncFromSyncSyntax

/-!
Full non-strict source with a callable data property, an accessor, two actual assignment targets and both comparisons. The same receiver is required after calling the function and reading the attribute.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallBase
open Values (Text)
open GeneratorMeta (V key ascii unpack repack)
open Objects (ObjectId Heap Object Descriptor Outcome)
open Objects.Compound
open Objects.CallSequence (Target Action Argument Collected dispatch)
open WithEval (claim fetch assign context environment globalScope)

open AsyncFromSync (take textToken)
def lex := AsyncFromSync.lexAll

inductive Slot where
  | call | member
  deriving DecidableEq, Repr, Lean.ToExpr

def Slot.name : Slot → String
  | .call => "viaCall"
  | .member => "viaMember"

structure Program where
  method : Slot
  getter : Slot
  deriving DecidableEq, Repr, Lean.ToExpr

namespace Read

def body (t : Runtime.Tokens) : Option (Slot × Runtime.Tokens) := do
  let t ← take [.lp,.rp,.lc] t
  let (dest,t) ← match t with
    | ⟨.word "viaCall",_⟩::t => pure (Slot.call,t)
    | ⟨.word "viaMember",_⟩::t => pure (Slot.member,t)
    | _ => none
  pure (dest,← take [.eq,.word "this",.semi,.rc] t)

def same (slot : Slot) (t : Runtime.Tokens) : Option Runtime.Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word slot.name,.comma,.word "obj",.comma] t
  let (_,t) ← textToken t
  take [.rp,.semi] t

end Read

def parse (t : Runtime.Tokens) : Option Program := do
  let t ← take [.word "var",.word "viaMember",.comma,.word "viaCall",.semi] t
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "method",.colon,.word "function"] t
  let (m,t) ← Read.body t
  let (g,t) ← Read.body (← take [.comma,.word "get",.word "attribute"] t)
  let t ← take [.rc,.semi,.word "with",.lp,.word "obj",.rp,.lc] t
  let t ← take [.word "method",.lp,.rp,.semi,.word "attribute",.semi,.rc] t
  let [] ← Read.same .member (← Read.same .call t) | none
  pure ⟨m,g⟩

end JsProof.Test262.CallBase
