import Test262ClassEvalSyntax

/-!
Reparse the complete string supplied to eval. Token markers stand for
the contiguous arrow and the two brackets outside quoted text. The input
alphabet excludes all three marker characters, escapes and comments.
Only keys absent from the ordinary primordial prototype are admitted.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

namespace Read

def take : List Kind → Tokens → Option Tokens
  | [], ts => some ts
  | k::ks,ts => do take ks (← eat k ts)

def arrow : Tokens → Option Tokens
  | ⟨.lp,_⟩::⟨.rp,_⟩::⟨.colon,false⟩::tail => some tail
  | _ => none

def noLine (ts : Tokens) : Option Tokens := do
  let t :: _ := ts | none
  guard (!t.line)
  return ts

def mark : Option Char → List Char → List Char
  | _,[] => []
  | none,'='::'>'::tail => ':'::mark none tail
  | none,'['::tail => '!'::mark none tail
  | none,']'::tail => '*'::mark none tail
  | none,c::tail =>
    c :: mark (if c == '\'' || c == '"' then some c else none) tail
  | some q,c::tail =>
    c :: mark (if c == q then none else some q) tail

def ascii (t : Text) : Option (List Char) :=
  if t.all (fun u => u < 128) then some (t.map Char.ofNat) else none

def innerTokens (t : Text) : Option Tokens := do
  let chars ← ascii t
  guard (!chars.any (fun c => c == ':' || c == '!' || c == '*' || c == '/' ||
    c == '\\' || c.toNat == 96))
  let .ok ts := Classes.lexAll (String.ofList (mark none chars)) | none
  return ts

def property : Tokens → Option (Text × Tokens)
  | ⟨.dot,_⟩::⟨.word key,_⟩::tail => do
    guard (Realm.available key)
    return ((bytes key).map Char.toNat,tail)
  | ⟨.bang,_⟩::⟨.text key,_⟩::⟨.times,_⟩::tail => do
    guard (Realm.available (String.ofList (← ascii key)))
    return (key,tail)
  | _ => none

def probe (ts : Tokens) : Option (Leaf × Tokens) := do
  if let some rest := eat (.word "arguments") ts then return (.arguments,rest)
  if let some rest := take [.word "new",.dot,.word "target"] ts then return (.newTarget,rest)
  let ts ← eat (.word "super") ts
  if let some rest := take [.lp,.rp] ts then
    if let some (key,tail) := property rest then return (.superCall (some key),tail)
    return (.superCall none,rest)
  let (key,rest) ← property ts
  return (.superProperty key,rest)

def assignment (setup : Setup) (ts : Tokens) : Option Tokens := do
  let key ← setup.flag
  take [.word key,.assign,.word "true",.semi] ts

def inner (setup : Setup) (ts : Tokens) : Option Code := do
  let before := assignment setup ts
  let ts := before.getD ts
  let delay := arrow ts
  let (leaf,tail) ← probe (delay.getD ts)
  let [] ← terminate tail | none
  return ⟨before.isSome,if delay.isSome then .arrow leaf else .immediate leaf⟩

def subscript (setup : Setup) (text : Text) : Option Code := do
  let ts ← innerTokens text
  inner setup ts

theorem decoded {setup text code} (ok : subscript setup text = some code) :
    ∃ ts, innerTokens text = some ts ∧ inner setup ts = some code :=
  splitBind ok

theorem complete {setup ts code} (ok : inner setup ts = some code) :
    let before := assignment setup ts
    let rest := before.getD ts
    let delay := arrow rest
    ∃ leaf tail, probe (delay.getD rest) = some (leaf,tail) ∧ terminate tail = some [] ∧
      code.write = before.isSome ∧ code.term.leaf = leaf := by
  rw [inner] at ok
  obtain ⟨⟨leaf,tail⟩,read,ok⟩ := splitBind ok
  obtain ⟨remaining,finished,ok⟩ := splitBind ok
  cases remaining with
  | cons => cases ok
  | nil =>
    cases ok
    refine ⟨leaf,tail,read,finished,rfl,?_⟩
    dsimp only
    split <;> rfl

end Read
end JsProof.Test262.Classes.FieldEval
