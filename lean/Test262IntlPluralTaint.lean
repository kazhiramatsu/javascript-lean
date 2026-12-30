import Test262IntlPluralTaintRealm
import Test262IntlDateFractionSyntax

/-!
Both complete Scripts. The last var declarations have empty completions, inheriting the normal undefined value of taintProperties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralTaint
open Values Objects


open GeneratorMeta (key)
open Objects.Intl
open IntlDateFraction (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlDateFraction.lexAll
structure Program where
  n : Nat
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "taintProperties",.lp,.lb,.str (Options.ascii "type"),.rb,.rp,.semi] ts
  let t ← take [.word "var",.word "pr",.eq,.word "new",.word "Intl",.dot,.word "PluralRules",.lp,.rp,.semi] t
  let [⟨.number n,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] ← take [.word "var",.word "time",.eq,.word "pr",.dot,
    .word "select",.lp] t | none
  return ⟨n⟩

def verify (p : Program) := IntlPluralExact.numeralOK p.n

structure Passed (p : Program) : Prop where
  installed : PrototypeTaint.Completed {} 21 keys poisoned
  inherited : ∀ k ∈ keys, ∀ v, Fires k v
  constructor : IntlConstruction.Proper .plural .omitted initial 26 made
  nullProto : EmptyOptions.Clean .plural made
  method : Get IntlConstruction.calls ready 26 (key "select") (.object 26) 2
    (.normal (.object 11),ready)
  currentEdition : category p.n
  precedingEdition : previous p.n
  unchanged : ready.node 0 = some poisoned

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨applied,fun _ hit => fires hit,created,EmptyOptions.clean (by decide) _,read,current ok,
    prior _,poison_kept⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlPluralTaint
