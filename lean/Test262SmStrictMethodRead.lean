import Test262SmStrictPutAction
import ObjectBoxingLaws
import ObjectArrayLiteral

/-!
The member function is strict even in the ordinary Script. Test both the value observed at entry and the value in the second array slot. Reject line breaks after return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictMethod
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictPut (same assignment props realm)
open SmStrictReceiver (Frame recv)



abbrev lex := SmGeneratorSyntax.lex

structure Program where
  receiver : Text
  inner : Text
  outer : Text
  deriving Repr,Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "f",.eq,.word "String",.dot,.word "prototype",.dot,
    .word "m",.eq,.word "function",.lp,.rp,.lc,SmGeneratorSyntax.directive,.semi] ts
  let (first,t) ← textToken (← take [.word "this",.comma] (← same t))
  let t ← tight (← take [.rp,.semi,.word "return"] t)
  let (x,t) ← textToken (← take [.lb,.word "this",.dot,.word "m",.comma,.word "this",.rb,
    .semi,.rc,.semi,.word "var",.word "a",.eq] t)
  let t ← take [.dot,.word "m",.lp,.rp,.semi] t
  let t ← take [.word "a",.lb,.number 0,.rb,.comma,.word "f",.rp,.semi] (← same t)
  let (second,t) ← textToken (← take [.word "a",.lb,.number 1,.rb,.comma] (← same t))
  let [] ← take [.rp,.semi] t | none
  pure ⟨x,first,second⟩

def string (s : Text) : V := .primitive (.text s)

def method : V := .object SmStrictReceiver.Target.strict.id
def stringProto : V := .object SmStrictReceiver.Kind.string.proto

def write (m : Bool) := assignment m stringProto "m" method

def put (m : Bool) (h : Store) : Option Store := do
  let (.normal v,t) ← Assignment.run (write m) h | none
  guard (decide (v = method))
  pure t

theorem installed {m h t} (ok : put m h = some t) :
    Assignment.Executes (write m) h (.normal method,t) := by
  obtain ⟨⟨c,u⟩,hit,ok⟩ := unpack ok
  cases c with
  | normal v =>
    obtain ⟨_,test,ok⟩ := unpack ok
    cases ok
    have eq : v = method := of_decide_eq_true (guarded test)
    rw [eq] at hit
    exact Assignment.run_iff.mp hit
  | _ => cases ok

end JsProof.Test262.SmStrictMethod
