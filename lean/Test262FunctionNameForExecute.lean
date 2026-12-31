import Test262FunctionNameForRead

/-! The table iterator is consumed once. Resolve and check the exact expanded text separately in each activation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

def check (p : Program) := checkAll (assertName p) p.entries

def Verified (p : Program) := Checked (NameOf p) p.entries

theorem explicit {f : Form} {label : String} (own : f.label = some label) (hint : Text) :
    title f hint = FunctionMetadata.ascii label := by rw [title,own]

theorem anonymous {f : Form} (free : f.label = none) (hint : Text) :
    title f hint = hint := by rw [title,free]

end JsProof.Test262.FunctionNameFor
