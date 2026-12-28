import Test262ValueChoiceRead

/-!
Read the complete helper declarations and every assignment, expected value, callback and assertion. Unsupported functions and leftover tokens are rejected, including after an apparently decisive expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ValueChoice
open Values (Tree Logical Output Interpreter)
open GeneratorMeta (V flag)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Objects.Properties (truthy)
open Values (Datum Text Number)
open GeneratorMeta (num ascii key str unpack repack)
open Objects (Object ObjectId Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

namespace Read

def optionalMessage : Reader (Option Text)
  | ⟨.comma,_⟩::ts => do
    let (msg,t) ← textToken ts
    pure (some msg,t)
  | ts => some (none,ts)

def poison (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "poison",.lp,.rp,.lc] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← AsyncFromSync.start "throw" t)
  let (msg,t) ← textToken t
  pure (msg,← take [.rp,.semi,.rc] t)

def morePoison (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "morePoison",.lp,.rp,.lc] t
  let (msg,t) ← textToken (← AsyncFromSync.start "throw" t)
  pure (msg,← take [.semi,.rc] t)

def functions : Reader Functions
  | ⟨.word "function",_⟩::t => do
    let (msg,t) ← poison t
    match t with
    | ⟨.word "function",_⟩::t => do
      let (extra,t) ← morePoison t
      pure (⟨some msg,some extra⟩,t)
    | _ => pure (⟨some msg,none⟩,t)
  | ts => some ({},ts)

def binding : Reader (Option (String × Atom))
  | ⟨.word "var",_⟩::⟨.word name,_⟩::t => do
    guard (name = "str" ∨ name = "obj" ∨ name = "s")
    let (a,t) ← atom (← take [.eq] t)
    match a with
    | .literal _ | .object _ | .symbol => pure (some (name,a),← take [.semi] t)
    | _ => none
  | t => some (none,t)

def same : Reader Command := fun ts => do
  let (actual,t) ← expr (← take [.lp] ts)
  let (expected,t) ← expr (← take [.comma] t)
  let (msg,t) ← optionalMessage t
  pure (.same actual expected msg,← take [.rp,.semi] t)

/-- The callback is an expression statement. Its start must not be a
block, a directive or any other unsupported statement prefix. -/
def throws : Reader Command := fun ts => do
  let t ← take [.lp,.word "Test262Error",.comma,.word "function",.lp,.rp,.lc] ts
  let ⟨.word name,_⟩::_ := t | none
  guard (name = "null" ∨ name = "undefined" ∨ name = "poison")
  let (e,t) ← expr t
  let (msg,t) ← optionalMessage (← take [.semi,.rc] t)
  pure (.throws e msg,← take [.rp,.semi] t)

def command : Reader Command
  | ⟨.word "x",_⟩::⟨.eq,_⟩::t => do
    let (e,t) ← expr t
    pure (.assign e,← take [.semi] t)
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::t => same t
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "throws",_⟩::t => throws t
  | _ => none

def commands : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | n+1,t => do
    let (c,t) ← command t
    let (cs,t) ← commands n t
    pure (c::cs,t)

def script : Reader Program
  | ⟨.word "var",_⟩::⟨.word "x",_⟩::⟨.semi,_⟩::t => do
    let (slot,t) ← binding t
    let (f,t) ← functions t
    let (cs,t) ← commands 48 t
    pure (⟨true,slot,f,cs⟩,t)
  | ⟨.word "var",_⟩::⟨.word "sym",_⟩::t => do
    let t ← take [.eq,.word "Symbol",.lp,.rp,.semi] t
    let (cs,t) ← commands 48 t
    pure (⟨false,some ("sym",.symbol),{},cs⟩,t)
  | _ => none

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff caller p).mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      ∀ mode, Effects mode p := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,parse_iff.mp parsed,fun mode => (check_iff mode p).mp verified⟩

end JsProof.Test262.ValueChoice
