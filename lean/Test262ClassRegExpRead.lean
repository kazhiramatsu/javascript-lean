import Test262ClassNativeSyntax
import Test262KeyedShapeSyntax
import Test262RegExpCursorRealm
import ObjectRegExpConstruct

/-!
Direct subclass declarations and calls. The name of the constructor,
local and receiver of each invocation must agree. Descriptor probes
are last because a property helper may mutate the target.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassRegExp
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded Probe)
open StringScripts (World getter)
open RegExpCursor (Context Method)
open RegExpSyntax (Literal)

abbrev Tokens := KeyedTable.Tokens
def lexAll := DataViewNumericScan.lexAll

structure Call where
  method : Method
  text : Text
  expected : Option Bool
  deriving Repr, Lean.ToExpr

structure Program where
  child : String
  name : String
  pattern : Datum
  calls : List Call
  probe : Option Probe
  deriving Repr, Lean.ToExpr

namespace Read
open ClassNative.Read (derived variableOf natural assertion close)
open KeyedTable.Read (take word text Reader)

def pattern : Reader Datum := fun t => do
  if let some (s,t) := text t then return (.text s,t)
  let (n,t) ← natural t
  return (.number (.ofNat n),t)

def call (x : String) : Reader Call := fun t => do
  if let some t := take [.word x,.dot,.word "exec",.lp] t then
    let (s,t) ← text t
    return (⟨.exec,s,none⟩,← take [.rp,.semi] t)
  let t ← assertion t
  let (s,t) ← text (← take [.word x,.dot,.word "test",.lp] t)
  let (answer,t) ← KeyedShape.Read.boolean (← take [.rp,.comma] t)
  return (⟨.test,s,some answer⟩,← close t)

def calls (x : String) : Nat → Reader (List Call)
  | 0 => fun t => some ([],t)
  | n+1 => fun t => do
    if let some (c,t) := call x t then
      let (cs,t) ← calls x n t
      return (c::cs,t)
    return ([],t)

def probe (x : String) : Tokens → Option (Option Probe)
  | [] => some none
  | t => do
    let (k,t) ← text (← take [.word "verifyProperty",.lp,.word x,.comma] t)
    guard (decide (k = Assignments.ascii "lastIndex"))
    return some (← KeyedShape.Read.probe t)

def program (t : Tokens) : Option Program := do
  let (cls,t) ← derived "RegExp" t
  guard (!Realm.names.contains cls)
  let (x,t) ← variableOf cls (← take [.rc] t)
  guard (x != "verifyProperty")
  let (p,t) ← pattern t
  let (cs,t) ← calls x 16 (← take [.rp,.semi] t)
  let q ← probe x t
  guard (q.isSome || cs.any fun c => c.expected.isSome)
  return ⟨cls,x,p,cs,q⟩

end Read

def parse := Read.program
end JsProof.Test262.ClassRegExp
