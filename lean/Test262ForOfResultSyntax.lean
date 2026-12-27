import Test262ForOfResultLaws

/-!
Read the complete expression supplying an iterator result. The
only regular expression literal is a flagless /regexp/ with no metacharacter.
A result getter can be installed only on a fresh ordinary object that lacks
the corresponding field. Getter bodies are closed expressions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.ResultAccess
open JsProof.Test262.Runtime (Lexeme)
open JsProof.Test262.Runtime.Lex (Part)
open AsyncFromSync (take tight textToken)
open GeneratorMeta (ascii)

/-- A marker outside the spelling of any IdentifierName accepted by
the ordinary scanner. The parser only admits this marker immediately
after the assignment operator for firstIterResult. -/
def regexMarker := Lexeme.word "/regexp/"

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '/','r'::'e'::'g'::'e'::'x'::'p'::'/'::cs =>
    if cs.head?.any idPart then none else some (.symbol regexMarker,cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,tail) ← piece line c cs
    let remaining ← scan n p.after tail
    pure (p.emit line remaining)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "for-of-result" "unsupported result syntax"

def primitive : Reader Primitive
  | ⟨.word "NaN",_⟩ :: ts => some (.nan,ts)
  | ⟨.minus,_⟩ :: ⟨.number 0,_⟩ :: ts => some (.minusZero,ts)
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (msg,ts) := match textToken ts with
      | some (s,more) => (some s,more)
      | none => (none,ts)
    pure (.symbol msg,← take [.rp] ts)
  | ts => do
    let (x,ts) ← Completions.literal ts
    pure (.scalar x,ts)

def operand (ts : Tokens) : Option (Operand × Tokens) := do
  match take [.lc,.rc] ts with
  | some tail => pure (.object,tail)
  | none =>
    let (x,tail) ← primitive ts
    pure (.primitive x,tail)

def phrase : List Lexeme := [.word "function",.lp,.rp,.lc]

def ret (ts : Tokens) : Option Tokens := do
  tight (← take [.word "return"] ts)

def trapIf (name : String) (ts : Tokens) : Option Tokens := do
  ret (← take [.word "if",.lp,.word "name",.same,.str (ascii name),.rp,.lc] ts)

def proxyShape (ts : Tokens) : Option (Shape × Tokens) := do
  let ts ← take [.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "get",.colon,
    .word "function",.lp,.word "receiver",.comma,.word "name",.rp,.lc] ts
  let (done,ts) ← AsyncFromSync.booleanToken (← trapIf "done" ts)
  let ts ← take [.semi,.rc] ts
  let (value,ts) ← Completions.literal (← trapIf "value" ts)
  let (e,ts) ← poison (← take [.semi,.rc] ts)
  pure (.proxy done value e,← take [.rc,.rc,.rp] ts)

def objectShape (ts : Tokens) : Option (Shape × Tokens) := do
  let (value,tail) ← if let some more := take [.word "value",.colon] ts then do
    let (v,more) ← Completions.literal more
    pure (Slot.data v,more)
  else pure (.absent,ts)
  match take [.rc] tail with
  | some ts => pure (.ordinary .absent value,ts)
  | none =>
    let sep : List Lexeme := match value with
      | .absent => []
      | _ => [.comma]
    let ts ← take (sep ++ [.word "done",.colon]) tail
    let (d,tail) ← operand ts
    pure (.ordinary (.data d) value,← take [.rc] tail)

def shape : Reader Shape
  | ⟨.word "/regexp/",_⟩ :: ts => some (.regex,ts)
  | ⟨.lc,_⟩ :: ts => objectShape ts
  | ⟨.word "new",line⟩ :: ts => proxyShape (⟨.word "new",line⟩ :: ts)
  | ts => do
    let (v,tail) ← primitive ts
    pure (.primitive v,tail)

def descriptor := take [.word "Object",.dot,.word "defineProperty",.lp]

def defineGetter (x : Shape) (ts : Tokens) : Option (Shape × Tokens) := do
  match descriptor ts with
  | none => pure (x,ts)
  | some more =>
    let .ordinary done value := x | none
    let ts ← take [.word "firstIterResult",.comma] more
    let (key,ts) ← textToken ts
    let ts ← take ([.comma,.lc,.word "get",.colon] ++ phrase) ts
    let ts ← ret ts
    let (newShape,ts) ← if key = ascii "done" then do
      let .absent := done | none
      let (v,ts) ← AsyncFromSync.booleanToken ts
      pure (Shape.ordinary (.getter (flag v)) value,ts)
    else do
      guard (key = ascii "value")
      let .absent := value | none
      let (v,ts) ← smallNumber ts
      pure (.ordinary done (.getter (.num v)),ts)
    pure (newShape,← take [.semi,.rc,.rc,.rp,.semi] ts)

end JsProof.Test262.ForOf.ResultAccess
