import Test262AsyncFromSyncObserve
import Test262Source
import Test262RuntimeLex

/-!
Script reader shared by both modes. Preserve newlines in comments
for all restricted productions. ASI is used only at the end of input,
at a right brace or ahead of a word starting the next statement.
Bindings and callback formals are fixed by the surrounding productions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens

def lexAll (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Runtime.Lex.scan false (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "from-sync" "outside the admitted Script token grammar"

theorem scanned {body : String} {ts : Tokens} (h : lexAll body = .ok ts) :
    Runtime.Lex.Scanned false false (bytes body) ts := by
  unfold lexAll at h
  dsimp only at h
  cases scan : Runtime.Lex.scan false ((bytes body).length+1) false (bytes body) with
  | none => rw [scan] at h; cases h
  | some us => rw [scan] at h; cases h; exact Runtime.Lex.scan_sound scan

def take : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | e :: es, t :: ts => if t.lexeme = e then take es ts else none
  | _ :: _, [] => none

def tight : Tokens → Option Tokens
  | t :: ts => if t.line then none else some (t :: ts)
  | [] => none

def start (word : String) (ts : Tokens) : Option Tokens := do
  tight (← take [.word word] ts)

def finish : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩ :: ts => some ts
  | t :: ts =>
    match t.lexeme with
    | .rc => some (t :: ts)
    | .word _ => if t.line then some (t :: ts) else none
    | _ => none

def textToken : Tokens → Option (Values.Text × Tokens)
  | ⟨.str s,_⟩ :: ts => some (s,ts)
  | _ => none

def numberToken : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩ :: ts => some (n,ts)
  | _ => none

def booleanToken : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩ :: ts => some (true,ts)
  | ⟨.word "false",_⟩ :: ts => some (false,ts)
  | _ => none

def optionalComma (ts : Tokens) := (take [.comma] ts).getD ts

def endObject (ts : Tokens) := take [.rc] (optionalComma ts)

def endFunction (ts : Tokens) : Option Tokens := do take [.rc] (← finish ts)

def message (extra : List Lexeme) (ts : Tokens) : Option Tokens := do
  let (_,ts) ← textToken ts
  match take [.plus] ts with
  | some ts =>
    guard (!extra.isEmpty)
    take extra ts
  | none => pure ts

def assertionEnd (extra : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ts ← match take [.comma] ts with
    | some ts => message extra ts
    | none => pure ts
  finish (← take [.rp] ts)

def errorDeclaration (ts : Tokens) : Option (Bool × Tokens) := do
  match take [.word "var",.word "thrownError"] ts with
  | none => pure (false,ts)
  | some ts =>
    let ts ← take [.eq,.word "new",.word "Error",.lp] ts
    let (_,ts) ← textToken ts
    let ts ← finish (← take [.rp] ts)
    pure (true,ts)

def throwSaved (hasError : Bool) (ts : Tokens) : Option Tokens := do
  guard hasError
  take [.word "thrownError"] (← start "throw" ts)

def throwTest (extra : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "new",.word "Test262Error",.lp] (← start "throw" ts)
  take [.rp] (← message extra ts)

def readWrapper (ts : Tokens) : Option (Wrapper × Tokens) := do
  match take [.word "Promise",.dot,.word "resolve",.lp] ts with
  | some ts =>
    let (n,ts) ← numberToken ts
    pure (.fulfilled (.num n),← take [.rp] ts)
  | none =>
    let (n,ts) ← numberToken ts
    pure (.plain (.num n),ts)

def readRecord (hasError : Bool) (ts : Tokens) : Option (Record × Tokens) := do
  let ts ← take [.lc] ts
  match take [.word "get"] ts with
  | some ts =>
    let ⟨.word prop,_⟩ :: ts := ts | none
    let ts ← take [.lp,.rp,.lc] ts
    let ts ← endFunction (← throwSaved hasError ts)
    let ts ← take [.comma] ts
    match prop with
    | "done" =>
      let (_,ts) ← numberToken (← take [.word "value",.colon] ts)
      pure (.doneThrows .saved,← endObject ts)
    | "value" =>
      let (d,ts) ← booleanToken (← take [.word "done",.colon] ts)
      pure (.valueThrows d .saved,← endObject ts)
    | _ => none
  | none =>
    let (v,ts) ← readWrapper (← take [.word "value",.colon] ts)
    let (d,ts) ← booleanToken (← take [.comma,.word "done",.colon] ts)
    pure (.values d v,← endObject ts)

def readMethod (hasError : Bool) (name : String) (ts : Tokens) :
    Option (Method × Tokens) := do
  match take [.word "get",.word name,.lp,.rp,.lc] ts with
  | some ts =>
    guard (name != "next")
    pure (.getThrows .saved,← endFunction (← throwSaved hasError ts))
  | none =>
    let ts ← take [.word name,.lp,.rp,.lc] ts
    match take [.word "throw"] ts with
    | some _ => pure (.callThrows .saved,← endFunction (← throwSaved hasError ts))
    | none =>
      let ts ← start "return" ts
      match numberToken ts with
      | some (_,ts) => pure (.primitive,← endFunction ts)
      | none =>
        let (record,ts) ← readRecord hasError ts
        pure (.object record,← endFunction ts)

end JsProof.Test262.AsyncFromSync
