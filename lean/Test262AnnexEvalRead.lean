import Test262AnnexEvalBodyRead
import Test262AnnexEvalRun

/-!
String literal chunks include any source line continuations as decoded by Text.quoted. Join the UTF-16 units before tokenization. Every inner token is freshly obtained from this data, without parsing source on the host. The argument grammar here is ASCII. Require at least one Annex B declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open Values (Text)
open GeneratorMeta (unpack repack)

def pieces : Reader (List Text)
  | ⟨.str s,_⟩::⟨.plus,_⟩::ts => do
    let (texts,t) ← pieces ts
    pure (s::texts,t)
  | ⟨.str s,_⟩::ts => some ([s],ts)
  | _ => none

def concat : List Text → Text
  | [] => []
  | s::ss => s ++ concat ss

def decodeArgument (texts : List Text) : Option Code := do
  let s := concat texts
  guard (s.all (fun n => n < 128))
  guard ((ScopeEval.Inner.code s).map Char.toNat = s)
  let ts ← Runtime.Lex.scan false (s.length+1) false (ScopeEval.Inner.code s)
  decode ts

def Decoded (texts : List Text) (cs : Code) :=
  let s := concat texts
  s.all (fun n => n < 128) = true ∧ (ScopeEval.Inner.code s).map Char.toNat = s ∧
  ∃ ts, Runtime.Lex.Scanned false false (ScopeEval.Inner.code s) ts ∧
    decode ts = some cs ∧ Complete ts cs

theorem decoded {texts cs} (ok : decodeArgument texts = some cs) : Decoded texts cs := by
  obtain ⟨_,a,ok⟩ := unpack ok
  obtain ⟨_,b,ok⟩ := unpack ok
  obtain ⟨_,scan,parseBody⟩ := unpack ok
  exact ⟨ScopeEval.allowed a,ScopeEval.allowed b,_,Runtime.Lex.scan_sound scan,
    parseBody,complete parseBody⟩

def actual (ts : Tokens) : Option (List Text × Tokens) := do
  let (chunks,t) ← pieces (← take [.word "eval",.lp] ts)
  pure (chunks,← take [.rp,.semi] t)

def procedure (ts : Tokens) : Option Script := do
  let (x,t) ← slot (← take [.word "var"] ts)
  let t ← take [.semi,.lp,.word "function",.lp,.rp,.lc] t
  let (chunks,t) ← actual t
  let following ← decode (← take [.rc,.lp,.rp,.rp,.semi] t)
  pure ⟨some x,[],.procedure,chunks,following⟩

def globalCall : Reader (Route × List Text)
  | ⟨.lp,_⟩::ts => do
    let t ← take [.number 0,.comma,.word "eval",.rp,.lp] ts
    let (chunks,t) ← pieces t
    pure ((.indirect,chunks),← take [.rp,.semi] t)
  | ts => do
    let (chunks,t) ← actual ts
    pure ((.direct,chunks),t)

def globalScript (ts : Tokens) : Option Script := do
  let (prior,t) ← match ts with
    | ⟨.lc,_⟩::_ => do
      let (b,t) ← branch ts
      pure ([Command.block b],t)
    | _ => pure ([],ts)
  let ((route,chunks),t) ← globalCall t
  pure ⟨none,prior,route,chunks,← decode t⟩

def outer : Tokens → Option Script
  | ⟨.word "var",b⟩::t => procedure (⟨.word "var",b⟩::t)
  | ts => globalScript ts

def parse (ts : Tokens) : Option Program := do
  let script ← outer ts
  let body ← decodeArgument script.argument
  guard (!(legacy body).isEmpty)
  pure ⟨script,body⟩

theorem parsed {ts p} (ok : parse ts = some p) :
    outer ts = some p.script ∧ Decoded p.script.argument p.body ∧
    (legacy p.body).isEmpty = false := by
  obtain ⟨_,out,ok⟩ := unpack ok
  obtain ⟨_,inside,ok⟩ := unpack ok
  obtain ⟨⟨⟩,nonempty,eq⟩ := unpack ok
  cases eq
  have proof := ScopeEval.allowed nonempty
  rw [Bool.not_eq_true'] at proof
  exact ⟨out,decoded inside,proof⟩

end JsProof.Test262.AnnexEval
