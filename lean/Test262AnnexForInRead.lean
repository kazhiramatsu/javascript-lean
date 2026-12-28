import Test262AnnexForInCheck
import Test262AsyncFromSyncSyntax

/-!
One or more ordinary function expressions invoked immediately. The local declarations must match each initializer, RHS and body, and each call includes at least one assertion over declared cells. All semicolons and closing tokens are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexForIn
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken)

abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def optional (head : List Lexeme) (ts : Tokens) : Bool × Tokens :=
  match take head ts with
  | some rest => (true,rest)
  | none => (false,ts)

def seed (useEffects : Bool) (ts : Tokens) : Option (Seed × Tokens) := do
  if useEffects then
    match ts with
    | ⟨.lp,_⟩::rest => do
      let t ← take [.increment,.word "effects",.comma,.minus,.number 1,.rp] rest
      pure (.sequence,t)
    | _ => do
      let t ← take [.increment,.word "effects"] ts
      pure (.preIncrement,t)
  else
    pure (.zero,← take [.number 0] ts)

def head : Reader Form := fun ts => do
  let (effects,t) := optional [.word "var",.word "effects",.eq,.number 0,.semi] ts
  let (count,t) := optional [.word "var",.word "iterations",.eq,.number 0,.semi] t
  let (stored,t) := optional [.word "var",.word "stored",.semi] t
  let (i,t) ← seed effects (← take [.word "for",.lp,.word "var",.word "a",.eq] t)
  let t ← take [.word "in"] t
  let t ← if stored then take [.word "stored",.eq,.word "a",.comma] t else pure t
  let (nonempty,t) := optional [.word "a",.colon,.number 0,.comma,.word "b",.colon,
    .number 1,.comma,.word "c",.colon,.number 2] (← take [.lc] t)
  let t ← take [.rc,.rp] t
  let t ← if count then take [.lc,.increment,.word "iterations",.semi,.rc] t
           else take [.semi] t
  pure (⟨i,stored,nonempty,count⟩,t)

def argument (p : Form) : Reader Slot
  | ⟨.word "a",_⟩::ts => some (.current,ts)
  | ⟨.word "stored",_⟩::ts => if p.capture then some (.stored,ts) else none
  | ⟨.word "iterations",_⟩::ts => if p.countBody then some (.iterations,ts) else none
  | ⟨.word "effects",_⟩::ts =>
    match p.seed with
    | .zero => none
    | _ => some (.effects,ts)
  | _ => none

def assertion (p : Form) : Reader Probe := fun ts => do
  let (q,t) ← argument p (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (neg,t) := optional [.minus] (← take [.comma] t)
  let (n,t) ← numberToken t
  let t := match t with
    | ⟨.comma,_⟩::⟨.str _,_⟩::rest => rest
    | _ => t
  pure (⟨q,neg,n⟩,← take [.rp,.semi] t)

def more (p : Form) : Nat → Reader (List Probe)
  | 0,_ => none
  | _+1,(⟨.rc,b⟩::t) => some ([],⟨.rc,b⟩::t)
  | fuel+1,t => do
    let (q,t) ← assertion p t
    let (qs,t) ← more p fuel t
    pure (q::qs,t)

def trial : Reader Trial := fun ts => do
  let (p,t) ← head (← take [.lp,.word "function",.lp,.rp,.lc] ts)
  let (q,t) ← assertion p t
  let (qs,t) ← more p t.length t
  pure (⟨p,q::qs⟩,← take [.rc,.rp,.lp,.rp,.semi] t)

def series : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (p,t) ← trial t
    pure (p::(← series fuel t))

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← trial ts
  pure (p::(← series t.length t))

end JsProof.Test262.AnnexForIn
