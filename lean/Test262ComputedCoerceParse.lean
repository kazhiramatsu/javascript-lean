import Test262ComputedCoerceSyntax

/-!
Preserve all primitive expectations. For dense arrays of property keys, a bare assertion on compareArray and the assert.compareArray helper both demand exact length and per-slot identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedCoerce
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Classes.WithComputed (Prim)
open ComputedOrder (Site Frame ValueDef Probe)
open ComputedAccess (fold Steps fold_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)

namespace Read
open ComputedAccess.Read (take text number same finish)

def logExpected (numeric second : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,
    .word (logName numeric second),.comma,.lb] ts
  let (n,t) ← number t
  pure (n,← finish (← take [.rb] t))

def expected (logs : Option Bool) (ts : Tokens) : Option (Option (Nat × Nat) × Tokens) := do
  match logs with
  | none => pure (none,ts)
  | some numeric =>
    let (a,t) ← logExpected numeric false ts
    let (b,t) ← logExpected numeric true t
    pure (some (a,b),t)

def translate : Lexeme → Option ComputedOrder.Tag
  | .word s => some (.word s)
  | .str s => some (.text s)
  | .number n => if n ≤ Classes.WithComputed.limit then some (.natural n) else none
  | .lp => some .lp
  | .rp => some .rp
  | .lb => some .lb
  | .rb => some .rb
  | .dot => some .dot
  | .comma => some .comma
  | .semi => some .semi
  | _ => none

def tail : Tokens → Option ComputedOrder.Tokens
  | [] => some []
  | t::ts => do pure (⟨← translate t.lexeme,t.line⟩::(← tail ts))

def probes (s : Site) : Nat → ComputedOrder.Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,⟨.word "assert",_⟩::⟨.lp,_⟩::t => do
    let t ← ComputedOrder.Read.take [.word "compareArray",.lp] t
    let (q,t) ← ComputedOrder.Read.query s t
    let t ← ComputedOrder.Read.take [.comma,.lb] t
    let (ks,t) ← ComputedOrder.Read.moreKeys ⟨false,false⟩ t.length t
    let t ← ComputedOrder.Read.endAssert (← ComputedOrder.Read.take [.rp] t)
    pure (.array q ks::(← probes s n t))
  | n+1,t => do
    let (a,t) ← ComputedOrder.Read.probe ⟨false,false⟩ s t
    pure (a::(← probes s n t))

end Read

def parse (ts : Tokens) : Option Program := do
  let (logs,t) ← Read.logs ts
  let (first,t) ← Read.hook logs false t
  let (second,t) ← Read.hook logs true t
  let t ← if logs.isSome then
      ComputedAccess.Read.take [.word "class",.word "C",.lc] t
    else ComputedAccess.Read.take [.word "var",.word "object",.eq,.lc] t
  let (entries,t) ← Read.entries logs.isSome t.length t
  guard (!entries.isEmpty)
  let (expected,t) ← Read.expected logs t
  let t ← ComputedAccess.Read.same t
  let (total,t) ← ComputedAccess.Read.number (← ComputedAccess.Read.take [.word "counter",.comma] t)
  let tokens ← Read.tail (← ComputedAccess.Read.finish t)
  let probes ← Read.probes (if logs.isSome then .instance else .literal) tokens.length tokens
  guard (!probes.isEmpty)
  pure ⟨first,second,expected,entries,total,probes⟩

end JsProof.Test262.ComputedCoerce
