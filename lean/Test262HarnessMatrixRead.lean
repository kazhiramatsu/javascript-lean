import Test262HarnessMatrixAtom

/-!
Require the complete eight-request function body and eight calls,
including the closing brace and end of input. Each item is read from
the tokens left by the previous item.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessMatrix
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame Attribute)
open HarnessRestore (install verifyWith Probed)
open DescriptorScripts (readKey)

def items (read : Read α) : Nat → Read (List α)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (x,ts) ← read ts
    let (xs,ts) ← items read n ts
    return (x::xs,ts)

def parse (ts : Tokens) : Option Program := do
  let ((symbol,assignValue),ts) ← start ts
  let (projections,ts) ← items request 8 ts
  let (rows,[]) ← items row 8 (← take [.rc] ts) | none
  return ⟨⟨symbol,assignValue,projections⟩,rows⟩

theorem count {read : Read α} {n ts xs tail} (ok : items read n ts = some (xs,tail)) :
    xs.length = n := by
  induction n generalizing ts xs with
  | zero => cases ok; rfl
  | succ n ih =>
    rw [items] at ok
    obtain ⟨⟨_,t⟩,_,rest⟩ := unpack ok
    obtain ⟨⟨ys,u⟩,ysRead,eq⟩ := unpack rest
    cases eq
    exact congrArg Nat.succ (ih ysRead)

end JsProof.Test262.HarnessMatrix
