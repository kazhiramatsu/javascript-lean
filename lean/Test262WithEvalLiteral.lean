import Test262WithEvalProgram
import Test262ForInGuardLex

/-!
The inner Script comes from the decoded direct eval argument. In the outer
Script the object initializer may end with a semicolon or a line break
before eval. Invoked functions have a single return with no intervening
line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight optionalComma finish)
open GeneratorMeta (unpack)

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def atom : Reader Atom
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "false",_⟩::ts => some (.boolean false,ts)
  | ⟨.word "true",_⟩::ts => some (.boolean true,ts)
  | ⟨.number n,_⟩::ts => some (.number n,ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | _ => none

def item : Reader Item
  | ⟨.word "function",_⟩::ts => do
    let ts ← take [.lp,.rp,.lc,.word "return"] ts
    let (n,ts) ← numberToken (← tight ts)
    pure (.constant n,← take [.semi,.rc] ts)
  | ⟨.lc,_⟩::⟨.word x,_⟩::⟨.colon,_⟩::ts => do
    guard (x == "a" || x == "b")
    let (v,ts) ← textToken ts
    pure (.record x v,← take [.rc] ts)
  | ⟨.lb,_⟩::ts => do
    let (a,ts) ← numberToken ts
    let (b,ts) ← numberToken (← take [.comma] ts)
    let (c,ts) ← numberToken (← take [.comma] ts)
    pure (.triple a b c,← take [.rb] ts)
  | ts => do
    let (v,rest) ← atom ts
    pure (.atom v,rest)

def body : Reader Update
  | ⟨.word "p1",_⟩::⟨.eq,_⟩::ts => do
    let (v,ts) ← item ts
    pure (.set v,ts)
  | ts => do
    let ts ← take [.word "del",.eq,.word "delete",.word "p1"] ts
    pure (.remove,ts)

def decode (ts : Tokens) : Option Update := do
  let (op,t) ← body (← take [.word "with",.lp,.word "myObj",.rp,.lc] ts)
  match t with
  | [⟨.rc,_⟩] | [⟨.semi,_⟩,⟨.rc,_⟩] => pure op
  | _ => none

def nested (s : Values.Text) : Option Update := do
  guard (s.all (fun x => x < 128))
  guard ((ScopeEval.Inner.code s).map Char.toNat = s)
  let ts ← Runtime.Lex.scan false (s.length+1) false (ScopeEval.Inner.code s)
  decode ts

theorem complete_inner {s op} (ok : nested s = some op) :
    s.all (fun x => x < 128) = true ∧ (ScopeEval.Inner.code s).map Char.toNat = s ∧
      ∃ ts, Runtime.Lex.Scanned false false (ScopeEval.Inner.code s) ts ∧ decode ts = some op := by
  obtain ⟨_,range,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  obtain ⟨ts,scanned,op⟩ := unpack ok
  exact ⟨ScopeEval.allowed range,ScopeEval.allowed same,ts,Runtime.Lex.scan_sound scanned,op⟩

def initializeObject (ts : Tokens) : Option (Item × Update × Tokens) := do
  let (old,ts) ← item (← take [.word "var",.word "myObj",.eq,.lc,.word "p1",.colon] ts)
  let (added,ts) ← match ts with
    | ⟨.comma,_⟩::⟨.word "del",_⟩::more => do
      let rest ← take [.colon,.word "false"] more
      pure (true,rest)
    | _ => some (false,ts)
  let next ← finish (← take [.rc] (optionalComma ts))
  let (arg,t) ← textToken (← take [.word "eval",.lp] next)
  let op ← nested arg
  guard (op.deleting = added)
  pure (old,op,← take [.rp,.semi] t)

end JsProof.Test262.WithEval
