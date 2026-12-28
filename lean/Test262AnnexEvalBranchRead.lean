import Test262AnnexEvalSyntax
import Test262AsyncFromSyncSyntax

/-!
Recognize one actual singleton block, a permitted Annex B.3.3 if, or a one-clause switch. Check both selected and unselected arms. A return value must follow the return keyword without a restricted line break. No general source evaluation is delegated to a host parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take start)

abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def literal : Reader Literal
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | _ => none

def functionBody : Reader Literal := fun ts => do
  let t ← take [.word "function",.word "f",.lp,.rp,.lc] ts
  match t with
  | ⟨.rc,_⟩::rest => pure (.undef,rest)
  | _ => do
    let (result,u) ← literal (← start "return" t)
    pure (result,← take [.semi,.rc] u)

def dummy := take [.word "function",.word "_f",.lp,.rp,.lc,.rc]

def conditional : Reader Block := fun ts => do
  let t ← take [.word "if",.lp] ts
  match t with
  | ⟨.word "true",_⟩::⟨.rp,_⟩::yes => do
    let (v,after) ← functionBody yes
    match after with
    | ⟨.word "else",_⟩::⟨.semi,_⟩::u => pure (⟨.leftEmpty,v⟩,u)
    | ⟨.word "else",_⟩::u => pure (⟨.bothLeft,v⟩,← dummy u)
    | _ => pure (⟨.leftSingle,v⟩,after)
  | ⟨.word "false",_⟩::⟨.rp,_⟩::no => do
    let (kind,u) ← match no with
      | ⟨.semi,_⟩::u => pure (Form.rightEmpty,u)
      | _ => do pure (Form.bothRight,← dummy no)
    let (v,after) ← functionBody (← take [.word "else"] u)
    pure (⟨kind,v⟩,after)
  | _ => none

def selection : Reader Block := fun ts => do
  let t ← take [.word "switch",.lp,.number 1,.rp,.lc] ts
  let (kind,t) ← match t with
    | ⟨.word "case",_⟩::⟨.number 1,_⟩::⟨.colon,_⟩::u => pure (Form.selectedCase,u)
    | ⟨.word "default",_⟩::⟨.colon,_⟩::u => pure (Form.fallback,u)
    | _ => none
  let (v,t) ← functionBody t
  pure (⟨kind,v⟩,← take [.rc] t)

def branch : Reader Block
  | ⟨.lc,_⟩::ts => do
    let (v,t) ← functionBody ts
    pure (⟨.block,v⟩,← take [.rc] t)
  | ⟨.word "if",b⟩::ts => conditional (⟨.word "if",b⟩::ts)
  | ts => selection ts

end JsProof.Test262.AnnexEval
