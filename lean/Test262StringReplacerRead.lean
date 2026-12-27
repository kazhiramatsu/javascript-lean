import Test262StringReplacerInput

/-! Distinct binding names prevent shadowing. Sharing one object across
receiver and replacement is allowed only when the actual references
in the invocation are the same binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringReplacer
abbrev lexAll := StringFlagsScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Datum)
open StringHook.Parser (fresh empty)
open StringPoison.Parser (count monitorBody)
open BigIntMethod.Parser (close)

structure Bindings where
  mode : Mode
  receiver : String
  replacement : String
  monitor : Option String

def names (v : Bindings) :=
  match v.monitor with
  | some n => [n,v.receiver]
  | none => [v.receiver,v.replacement]

def bindings : Reader Bindings
  | .word "var" :: .word name :: .gt :: .word "new" :: .word "String" :: .lp ::
      .text t :: .rp :: .semi :: xs => do
    let (other,tail) ← empty xs
    return (⟨.separate t,name,other,none⟩,tail)
  | ts => do
    let (n,more) ← counter ts
    let ((obj,msg),rest) ← monitorBody {} n more
    return (⟨.shared msg,obj,obj,some n⟩,rest)

def resolve (h : Header) (v : Bindings) (name : String) : Option Ref :=
  if name = h.pattern then some .pattern
  else if name = v.receiver then some .receiver
  else if name = v.replacement then some .replacement
  else none

def body (h : Header) (v : Bindings) : Option Body := do
  return ⟨← resolve h v h.fn.expectedThis,← resolve h v h.fn.expectedFirst,
    ← resolve h v h.fn.expectedSecond,h.fn.length,h.fn.result⟩

def method (h : Header) (v : Bindings) : Tokens → Option Tokens
  | .text _ :: .dot :: .word "replaceAll" :: .dot :: .word "call" :: .lp ::
      .word receiver :: .comma :: .word target :: .comma :: .word extra :: .rp ::
      .semi :: xs => do
    guard (receiver = v.receiver ∧ target = h.pattern ∧ extra = v.replacement)
    return xs
  | .word receiver :: .dot :: .word "replaceAll" :: .lp :: .word target ::
      .comma :: .word extra :: .rp :: .semi :: xs => do
    let .separate _ := v.mode | none
    guard (receiver = v.receiver ∧ target = h.pattern ∧ extra = v.replacement)
    return xs
  | _ => none

def expected (result : String) : Reader Datum
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual ::
      .comma :: xs => do
    guard (result = actual)
    let (d,more) ← literal xs
    return (d,← close none more)
  | _ => none

def total (name : String) : Reader Nat := fun ts => do
  let ((id,n),more) ← count ts
  guard (name = id)
  return (n,more)

def finish : Option String → Tokens → Option (Option Nat)
  | none,[] => some none
  | some monitor,ts => do
    let (n,[]) ← total monitor ts | none
    return some n
  | _,_ => none

def script (ts : Tokens) : Option Program := do
  let (h,more) ← header ts
  let (v,.word "var" :: .word ret :: .gt :: rest) ← bindings more | none
  guard (fresh (h.count :: h.pattern :: h.fn.first :: h.fn.second :: ret :: names v))
  let (value,xs) ← expected ret (← method h v rest)
  let (n,tail) ← total h.count xs
  return ⟨⟨h.rx,h.reason,v.mode⟩,← body h v,value,n,← finish v.monitor tail⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.script (ts.map (·.kind))

end JsProof.Test262.StringReplacer
