import Test262SmClassMembersNames
import NumberPrecision

/-!
Class elements retain their ordered code bodies and distinguish the unique syntactic constructor from computed keys. Recognize the dynamically compiled body only after scanning and consuming its complete cooked text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassOverwrite
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


abbrev lex := SmClassMembers.lex
abbrev piece := SmClassMembers.piece
abbrev scheme := SmClassMembers.scheme

inductive Effect where
  | empty
  | bump (byN : Nat)
  | raise (text : Text)
  | factory (source : Text) (byN : Nat)
  deriving Lean.ToExpr

structure Method where
  kind : ClassStatic.Kind
  constructorKey : Bool
  body : Effect
  deriving Lean.ToExpr

structure Class where
  ctor : Effect
  methods : List Method
  deriving Lean.ToExpr

structure Action where
  name : String
  definition : Class
  explicit : Option Nat
  call : Bool
  expected : Nat
  deriving Lean.ToExpr

structure Block where
  seed : Nat
  steps : List Action
  deriving Lean.ToExpr

structure Program where
  declaration : Block
  expression : Block
  deriving Lean.ToExpr

def increase (t : Tokens) : Option (Nat × Tokens) := do
  let (n,u) ← number (← take [.word "result",.addEq] t)
  pure (n,← finish u)

def compile (s : Text) : Option Nat := do
  let ts ← SmStrictSyntax.tokens s
  let (n,[]) ← increase ts | none
  pure n

def Dynamic (s : Text) (n : Nat) :=
  ∃ ts, SmStrictSyntax.tokens s = some ts ∧ SmStrictSyntax.Spelled s ts ∧ increase ts = some (n,[])

theorem compile_iff {s n} : compile s = some n ↔ Dynamic s n := by
  constructor
  · intro ok
    obtain ⟨t,lexed,a⟩ := unpack ok
    obtain ⟨⟨_,us⟩,read,done⟩ := unpack a
    cases us <;> cases done
    exact ⟨t,lexed,SmStrictSyntax.spelled lexed,read⟩
  · rintro ⟨_,lexed,_,read⟩;exact repack lexed (repack read rfl)

def effect (t : Tokens) : Option (Effect × Tokens) := do
  if let some u := take [.rc] t then return (.empty,u)
  if let some u := take [.word "throw"] t then
    let (s,u) ← textToken (← tight u)
    return (.raise s,← take [.rc] (← finish u))
  if let some u := take [.word "return"] t then
    let (s,u) ← textToken (← take [.word "new",.word "Function",.lp] (← tight u))
    let n ← compile s
    let u ← finish (← take [.rp] u)
    return (.factory s n,← take [.rc] u)
  let (n,u) ← increase t
  pure (.bump n,← take [.rc] u)

def method (t : Tokens) : Option (Method × Tokens) := do
  let k := SmClassMembers.header t
  guard (k.1 ≠ .generator)
  let (isCtor,u) ← if let some u := take [.lb,.str (ascii "constructor"),.rb] k.2 then
    pure (true,u)
  else do pure (false,← take [.word "method"] k.2)
  let (act,u) ← effect (← take [.rp,.lc] (← SmClassMembers.args k.1 (← take [.lp] u)))
  pure (⟨k.1,isCtor,act⟩,u)

def canConstruct : Effect → Bool
  | .empty | .bump _ => true
  | _ => false

def elements : Nat → Option Effect → Tokens → Option (Class × Tokens)
  | 0,_,_ => none
  | fuel+1,c,t => do
    if let some u := take [.rc] t then
      let some k := c | none
      return (⟨k,[]⟩,u)
    if let some u := take [.semi] t then return ← elements fuel c u
    if let some u := take [.word "constructor",.lp,.rp,.lc] t then
      guard c.isNone
      let (act,u) ← effect u
      guard (canConstruct act)
      return ← elements fuel (some act) u
    let (m,u) ← method t
    let (cls,u) ← elements fuel c u
    pure ({cls with methods:=m::cls.methods},u)

end JsProof.Test262.SmClassOverwrite
