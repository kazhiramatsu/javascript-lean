import Test262SmTypedAccessorCall

/-!
Check every accessor claim. Realm and local scripts use separate approvals for the host capability. A quoted string cannot stand for a symbol.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAccessor
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


abbrev lex := SmGeneratorSyntax.lex

structure Claim where
  x : Access
  expected : Text
  deriving Lean.ToExpr

inductive Program where
  | names (first : Claim) (others : List Claim)
  | foreign (count : Nat)
  deriving Lean.ToExpr

def Program.needsRealm : Program → Bool
  | .names .. => false
  | .foreign _ => true

def owner (ts : Tokens) : Option (Access × Tokens) := do
  if let some t := take [.comma,.word "Symbol",.dot,.word "species"] ts then
    return (.species,t)
  let t ← take [.dot,.word "prototype",.comma] ts
  if let some t := take [.word "Symbol",.dot,.word "toStringTag"] t then
    return (.proto .tag,t)
  let (s,t) ← textToken t
  if s = ascii "buffer" then return (.proto .buffer,t)
  if s = ascii "byteLength" then return (.proto .byteLength,t)
  if s = ascii "byteOffset" then return (.proto .byteOffset,t)
  guard (s = ascii "length")
  pure (.proto .length,t)

def assertion (t : Tokens) : Option (Claim × Tokens) := do
  let (x,t) ← owner (← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",
    .dot,.word "getOwnPropertyDescriptor",.lp,.word "TypedArray"] t)
  let (want,t) ← textToken (← take [.rp,.dot,.word "get",.dot,.word "name",.comma] t)
  pure (⟨x,want⟩,← take [.rp,.semi] t)

def more : Nat → Tokens → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← assertion t
    pure (x :: (← more n t))

def names (t : Tokens) : Option Program := do
  let t ← take [.word "let",.word "TypedArray",.eq,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "Float32Array",.dot,.word "prototype",.rp,.dot,.word "constructor",.semi] t
  let (x,t) ← assertion t
  pure (.names x (← more 11 t))

def foreign (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word "TypedArrayPrototype",.eq,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "Int8Array",.dot,.word "prototype",.rp,.semi] t
  let t ← take [.word "const",.lc,.word "get",.colon,.word "toStringTag",.rc,.eq,
    .word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "TypedArrayPrototype",
    .comma,.word "Symbol",.dot,.word "toStringTag",.rp,.semi] t
  let t ← take [.word "const",.word "otherGlobal",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.semi] t
  let t ← take [.word "for",.lp,.word "let",.word "constructor",.word "of",
    .word "anyTypedArrayConstructors",.rp,.lc] t
  let (n,t) ← number (← take [.word "let",.word "ta",.eq,.word "new",.word "otherGlobal",
    .lb,.word "constructor",.dot,.word "name",.rb,.lp] t)
  let [] ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "toStringTag",
    .dot,.word "call",.lp,.word "ta",.rp,.comma,.word "constructor",.dot,.word "name",
    .rp,.semi,.rc] t | none
  pure (.foreign n)

def parse (t : Tokens) := names t <|> foreign t

def Claim.test (a : Claim) :=
  HarnessSelf.equal (str a.x.entry.method.name) (.primitive (.text a.expected))

def Claim.TrueName (a : Claim) :=
  (∃ i h, Selected a.x i h) ∧ str a.x.entry.method.name = .primitive (.text a.expected)

theorem Claim.test_iff (a : Claim) : a.test = true ↔ a.TrueName := by
  rw [test,HarnessSelf.same_iff]
  exact ⟨fun e => ⟨selected a.x,e⟩,And.right⟩

def approved : Program → Bool
  | .names x xs => (x::xs).all Claim.test
  | .foreign n => decide (n ≤ 4096)

def Runs : Program → Prop
  | .names x xs => Roots .float32 ∧ ∀ a ∈ x::xs, a.TrueName
  | .foreign n => n ≤ 4096 ∧ Across n

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | names x xs =>
    rw [approved,Values.checked_all,Runs]
    exact ⟨fun h => ⟨roots _,fun a mem => a.test_iff.mp (h a mem)⟩,
      fun h a mem => a.test_iff.mpr (h.2 a mem)⟩
  | foreign n =>
    rw [approved,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,across h⟩,And.left⟩

def Pass (host strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p.needsRealm = host ∧ Runs p

theorem verified {raw header body : String} {ts p} {host : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (helper : p.needsRealm = host) (ok : approved p = true) (strict : Bool) :
    Pass host strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,helper,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass host strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p.needsRealm = host ∧
      approved p = true := by
  obtain ⟨ts,p,spelling,read,helper,checked⟩ := ok
  exact ⟨ts,p,spelling,read,helper,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedAccessor
