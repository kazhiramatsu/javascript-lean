import Test262SmTypedSearchWrite
import Test262SmClassMembersSyntax

/-!
Read the exact receiver, assigned value, search needle, direction and independently signed oracle. Only a literal negative zero is admitted for fromIndex. The shared brand preflight returns no early completion for this live view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSearch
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

open Values (Datum Number)
open TypedArrayIndex (Snapshot)
open TypedArrays.Search (Invoked run)
open TypedSearch (Stored backing)
open TypedArrayWrite (Layout State)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

structure Program where
  binding : String
  value : Nat
  needle : Nat
  reverse : Bool
  negative : Bool
  deriving Lean.ToExpr

def method : Tokens → Option (Bool × Tokens)
  | ⟨.word "indexOf",_⟩::t => some (false,t)
  | ⟨.word "lastIndexOf",_⟩::t => some (true,t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← cls (← take [.word "var"] ts)
  guard (x != "Uint8Array" && x != "assert")
  let t ← take [.eq,.word "new",.word "Uint8Array",.lp,.number 1,.rp,.semi] t
  let (v,t) ← number (← take [.word x,.lb,.number 0,.rb,.eq] t)
  let t ← SmClassMembers.same (← take [.semi] t)
  let (reverse,t) ← method (← take [.word x,.dot] t)
  let (needle,t) ← number (← take [.lp] t)
  let t ← take [.comma,.minus,.number 0,.rp,.comma] t
  let (negative,t) ← if let some t := take [.minus] t then some (true,t)
    else do pure (false,← take [.plus] t)
  let [] ← SmClassMembers.endCheck (← take [.number 0] t) | none
  pure ⟨x,v,needle,reverse,negative⟩

def Program.expected (p : Program) : V :=
  .primitive (.number (if p.negative then .negZero else .posZero))

def Program.method (p : Program) : ArraySearch.Method :=
  if p.reverse then .lastIndexOf else .indexOf

def Program.entry (p : Program) : TypedArrayBrands.Entry :=
  if p.reverse then ⟨18,.prototype,"lastIndexOf",1,.validate⟩
  else ⟨15,.prototype,"indexOf",1,.validate⟩

theorem installed (p : Program) :
    TypedArrayBrands.resolve .prototype p.entry.key = some p.entry := by
  cases p with | mk _ _ _ reverse _ => cases reverse <;> rfl

def Program.query (p : Program) : TypedSearch.Call :=
  ⟨p.method,.literal (numberValue p.needle),.literal (.number .negZero),
    .returns (.number (if p.negative then .negZero else .posZero))⟩

open TypedArrayFamily (projection address)
open TypedArrayStates (target)

def Lookup (p : Program) : Prop :=
  let h := projection .uint8 .prototype (.named p.entry.key)
  let k := TypedArrayProperties.propertyKey (.named p.entry.key)
  let args := [Value.primitive (numberValue p.needle),.primitive (.number .negZero)]
  (∀ cb : Calls Unit, Get cb h (address .prototype .uint8) k target 2
    (.normal (.object p.entry.id),h)) ∧
  TypedArrays.validate (site.store (.live 1)).slots (site.store (.live 1)).load target =
    .normal (site.record (.live 1)) ∧
  TypedArrayBrands.call (site.store (.live 1)) (.object p.entry.id) target args = none

theorem found (p : Program) : Lookup p := by
  have hit := TypedArrayStates.inherited_method (installed p) site (.live 1)
    [Value.primitive (numberValue p.needle),.primitive (.number .negZero)]
  refine ⟨hit.1,rfl,hit.2.trans ?_⟩
  cases p with | mk _ _ _ reverse _ => cases reverse <;> rfl

end JsProof.Test262.SmTypedSearch
