import Test262ForOfLiveRun

/-!
Read the initial collection and optional object identity, and restrict
all edits to a method of the same collection. Maps store pairs. Sets store
keys. The array literal has no elisions or element aliases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Live
open JsProof.Test262.Runtime (Lexeme)
open JsProof.Test262.Runtime.Lex (Part)
open AsyncFromSync (take)

/-- This symbol cannot come from an identifier. The strict inequality
punctuator is a single token, so a comment or newline cannot split it. -/
def different := Lexeme.word "!=="

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '!','='::'='::cs => some (.symbol different,cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,tail) ← piece line c cs
    let more ← scan n p.after tail
    pure (p.emit line more)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "for-of-live" "unsupported iteration token"

def atom (obj : Bool) : Reader Atom
  | ⟨.word "obj",_⟩ :: ts => if obj then some (.object singletonId,ts) else none
  | ⟨.word "NaN",_⟩ :: ts => some (.primitive (.number .nan),ts)
  | ts => do
    let (v,ts) ← Completions.literal ts
    pure (.primitive v.datum,ts)

def dense : Nat → Reader (List Atom)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← atom false ts
    if let some tail := take [.comma] ts then
      let (xs,ts) ← dense n tail
      pure (x::xs,ts)
    else pure ([x],← take [.rb] ts)

def start (ts : Tokens) : Option (Collection × Bool × Tokens) := do
  let ts ← take [.word "var"] ts
  if let some rest := take [.word "array",.eq,.lb] ts then
    let (xs,ts) ← dense 32 rest
    pure (.array xs,false,← semi ts)
  else
    let (paired,ts) ← match take [.word "map",.eq,.word "new",.word "Map"] ts with
      | some rest => some (true,rest)
      | none => do
        let rest ← take [.word "set",.eq,.word "new",.word "Set"] ts
        pure (false,rest)
    let ts ← take [.lp,.rp,.semi] ts
    let obj := take [.word "var",.word "obj",.eq,.lc,.rc,.semi] ts
    pure (.keyed paired [],obj.isSome,obj.getD ts)

def pair (obj : Bool) (ts : Tokens) : Option (Atom × Atom × Tokens) := do
  let (k,ts) ← atom obj ts
  let (v,ts) ← atom obj (← take [.comma] ts)
  pure (k,v,ts)

def message (k : Kind) (obj : Bool) (ts : Tokens) : Option (Edit × Tokens) := do
  let ts ← take [.word k.name,.dot] ts
  let call := fun name => take [.word name,.lp] ts
  let endCall := take [.rp,.semi]
  match k with
  | .array =>
    if let some tail := call "pop" then
      pure (.pop,← endCall tail)
    else
      let (v,ts) ← atom obj (← call "push")
      pure (.push v,← endCall ts)
  | .set | .map =>
    if let some tail := call "delete" then
      let (v,ts) ← atom obj tail
      pure (.keys (.remove v),← endCall ts)
    else if k = .map then
      let (key,v,ts) ← pair obj (← call "set")
      pure (.keys (.store key v),← endCall ts)
    else
      let (key,ts) ← atom obj (← call "add")
      pure (.keys (.store key key),← endCall ts)

def messages (k : Kind) (obj : Bool) : Nat → Reader (List Edit)
  | 0,_ => none
  | n+1,ts => do
    match message k obj ts with
    | none => pure ([],ts)
    | some (e,more) =>
      let (es,ts) ← messages k obj n more
      pure (e::es,ts)

def positions := ["first","second","third","fourth","fifth","sixth","seventh","eight"]

def sample (k : Kind) (obj : Bool) (ts : Tokens) : Option (Sample × Tokens) := do
  if k = .map then
    let (key,v,ts) ← pair obj (← take [.lb] ts)
    pure (.pair key v,← take [.rb] ts)
  else
    let (v,ts) ← atom obj ts
    pure (.one v,ts)

def declarations (k : Kind) (obj : Bool) : List String → Reader (List Sample)
  | [],ts => some ([],ts)
  | id::ids,ts => do
    if let some tail := take [.word "var",.word id,.eq] ts then
      let (x,ts) ← sample k obj tail
      let (xs,ts) ← declarations k obj ids (← semi ts)
      pure (x::xs,ts)
    else pure ([],ts)

end JsProof.Test262.ForOf.Live
