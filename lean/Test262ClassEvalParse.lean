import Test262ClassEvalRead

/-!
Successful parsing identifies both Scripts. The outer driver can
observe the flag after construction and before calling a saved instance.
Only a contextual SyntaxError raised while evaluating the callback can
satisfy assert.throws.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

namespace Read

def make (h : Header) := take [.word "new",.word h.name,.lp,.rp]

def selection (h : Header) (ts : Tokens) : Option (Selection × Tokens) := do
  let some tail := eat .dot ts | return (.object,ts)
  let tail ← eat (.word h.field) tail
  if let some rest := take [.lp,.rp] tail then return (.call,rest)
  return (.read,tail)

def marker (s : Setup) (ts : Tokens) : Option (Bool × Tokens) := do
  let name ← s.flag
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts
  let (.flag b,rest) ← literal ts | none
  return (b,← terminate (← eat .rp rest))

def finish (s : Setup) (sel : Selection) (written : Option Bool) (ts : Tokens) :
    Option Driver := do
  guard (sel != .object)
  let ts ← eat .comma ts
  let (value,tail) ←
    if let some tail := eat (.word "arguments") ts then do
      pure (← s.argument,tail)
    else literal ts
  let [] ← terminate (← eat .rp tail) | none
  return ⟨sel,.observe written value⟩

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def driver (s : Setup) (h : Header) (ts : Tokens) : Option Driver := do
  if let some xs := take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",
      .comma,.word "function",.lp,.rp,.lc] ts then
    let (sel,xs) ← selection h (← make h xs)
    let tail ← terminate (← take [.rc,.rp] (← terminate xs))
    if tail.isEmpty then return ⟨sel,.syntax none⟩
    let (b,[]) ← marker s tail | none
    return ⟨sel,.syntax (some b)⟩
  if let some tail := make h ts then
    let (sel,tail) ← selection h tail
    let (b,[]) ← marker s (← terminate tail) | none
    return ⟨sel,.effect b⟩
  if let some xs := mutable ts then
    let (instanceName,tail) ← localName s xs
    let (b,tail) ← marker s (← terminate (← make h (← eat .assign tail)))
    let (sel,tail) ← selection h (← eat (.word instanceName) (← same tail))
    return ← finish s sel (some b) tail
  let (sel,tail) ← selection h (← make h (← same ts))
  finish s sel none tail

structure Outer where
  setup : Setup
  header : Header
  driver : Driver
  deriving Repr

def outer (ts : Tokens) : Option Outer := do
  let (s,ts) ← setup ts
  let (h,ts) ← header s ts
  let observed ← driver s h ts
  return ⟨s,h,observed⟩

def Outer.complete (o : Outer) (code : Code) : Program :=
  let h := o.header
  ⟨o.setup,⟨h.name,h.parent,h.field,h.hidden,h.gate,
    ⟨h.site.position,h.site.direct,h.site.text,code⟩⟩,o.driver⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let outer ← Read.outer ts
  let code ← Read.subscript outer.setup outer.header.site.text
  return outer.complete code

def Parsed (ts : Tokens) (p : Program) : Prop :=
  (∃ o, Read.outer ts = some o ∧ p = o.complete p.decl.init.code) ∧
  Read.subscript p.setup p.decl.init.text = some p.decl.init.code

theorem parsed {ts p} (ok : parse ts = some p) : Parsed ts p := by
  rw [parse] at ok
  obtain ⟨o,outer,ok⟩ := splitBind ok
  obtain ⟨code,inside,ok⟩ := splitBind ok
  cases ok
  exact ⟨⟨o,outer,rfl⟩,inside⟩

theorem Parsed.payload {ts p} (ok : Parsed ts p) :
    ∃ tokens, Read.innerTokens p.decl.init.text = some tokens ∧
      Read.inner p.setup tokens = some p.decl.init.code :=
  Read.decoded ok.2
end JsProof.Test262.Classes.FieldEval
