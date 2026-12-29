import Test262TypedRABRestoredRead

/-!
A fixed Int8 view with prototype replacement using the normative
optional legacy accessor, one byte property and a single shrink.
All references and operands are consumed from the source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text)
open IteratorResize.Read (nat)

abbrev Tokens := Lex.Tokens
def lexAll := TypedRABRestored.lexAll

structure Program where
  start : Nat
  max : Nat
  count : Nat
  index : Nat
  inherited : Text
  value : Nat
  expected : Nat
  next : Nat
  deriving Repr, Lean.ToExpr

def parse (t : Tokens) : Option Program := do
  let (size,t) ← nat (← take [.word "const",.word "rab",.eq,
    .word "CreateResizableArrayBuffer",.lp] t)
  let (max,t) ← nat (← take [.comma] t)
  let (n,t) ← nat (← take [.rp,.semi,.word "const",.word "i8a",.eq,.word "new",
    .word "Int8Array",.lp,.word "rab",.comma,.decimal 0,.comma] t)
  let (i,t) ← nat (← take [.rp,.semi,.word "i8a",.dot,.word "__proto__",.eq,.lc] t)
  let (s,t) ← text (← take [.colon] t)
  let (v,t) ← nat (← take [.rc,.semi,.word "i8a",.lb,.decimal i,.rb,.eq] t)
  let same := TypedRABRestored.Read.same ++ [.word "i8a",.lb,.decimal i,.rb,.comma]
  let member := [KeyedTable.Read.Atom.decimal i,.word "in",.word "i8a"]
  let (want,t) ← nat (← take ([.semi] ++ same) t)
  let (k,t) ← nat (← take ([.rp,.semi,.word "assert",.lp] ++ member ++
    [.rp,.semi,.word "rab",.dot,.word "resize",.lp]) t)
  let [] ← take ([.rp,.semi] ++ same ++ [.word "undefined",.rp,.semi,.word "assert",
    .lp,.bang,.lp] ++ member ++ [.rp,.rp,.semi]) t | none
  return ⟨size,max,n,i,s,v,want,k⟩

def verify (p : Program) :=
  decide (p.start ≤ p.max ∧ p.max ≤ 4096 ∧ p.index < 10 ∧ p.index < p.count ∧
    p.count ≤ p.start ∧ p.next < p.count ∧ p.value ≤ 10 ∧ p.expected = p.value)
end JsProof.Test262.TypedRABPrototype
