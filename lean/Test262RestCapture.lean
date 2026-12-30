import Test262RestCaptureExec

/-!
Only dense expected lists participate in this compareArray projection. Keep the assignment index and actual argument sequence distinct and enforce the no-LineTerminator restriction before =>.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestCapture
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight)
open ArrayScripts (Realm arrayProto arrayCtor)
open Objects.Assign (lengthKey indexKey)
open Objects.FunctionDispatch (Request)
open RestArguments (deny root global initial packed object cell Captured capture numbers number message same)
open Arguments.Apply (Items Listed)

abbrev lex := TemplateValues.lex

def compare := take [.word "assert",.dot,.word "compareArray",.lp]

def literal (ts : Tokens) : Option (List Nat × Tokens) := do
  let (values,t) ← numbers .rb 33 (← take [.comma,.lb] ts)
  pure (values,← take [.rp,.semi] t)

def writeAt (i : Nat) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "arguments",.lb,.number i,.rb,.eq] ts
  let (v,t) ← number t
  pure (v,← take [.semi] t)

def modified (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "f",.lp,.word "a",.comma,.word "...",
    .word "rest",.rp,.lc] ts
  let (v,t) ← writeAt 0 t
  let (expected,t) ← number (← take [.word "a",.comma] (← same t))
  let (w,t) ← writeAt 1 (← message t)
  let (tail,t) ← literal (← take [.word "rest"] (← compare t))
  let (a::b::xs,t) ← numbers .rp 33 (← take [.rc,.word "f",.lp] t) | none
  let [] ← take [.semi] t | none
  pure (.change ⟨a,b,xs,v,w,expected,tail⟩)

def arrowBody (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "...",.word name,.rp] ts
  take [.arrow,.word name] (← tight t)

def nextArrow (ts : Tokens) : Option (Arrow × Tokens) := do
  let t ← compare ts
  let (immediate,t) ← if let some u := take [.word "fn",.lp] t then pure (false,u)
    else do
      let u ← arrowBody "args" (← take [.lp,.lp] t)
      pure (true,← take [.rp,.lp] u)
  let (xs,t) ← numbers .rp 33 t
  let (ys,t) ← literal t
  pure (⟨immediate,xs,ys⟩,t)

def arrowList : Nat → Tokens → Option (List Arrow)
  | 0,_ => none
  | n+1,ts => do
    let (p,t) ← nextArrow ts
    if t.isEmpty then return [p]
    pure (p::(← arrowList n t))

def declared (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "fn",.eq,.lp,.word "a",.comma,.word "b",.comma] ts
  let t ← arrowBody "c" t
  pure (.arrows (← arrowList 20 (← take [.semi] t)))

def parse (ts : Tokens) := modified ts <|> declared ts


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    TemplateValues.Scanner.Scanned [] false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,TemplateValues.scanned scan,parsed,run.1⟩

end JsProof.Test262.RestCapture
