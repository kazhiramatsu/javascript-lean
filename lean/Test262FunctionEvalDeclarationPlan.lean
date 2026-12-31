import Test262FunctionAnonymousBinding
import Test262ScopeEvalInstantiation

/-! A dynamic function's only body is direct eval followed by a return
of the evaluated declaration. It has no strict directive. Lex the outer
body and the eval source independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalDeclaration
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)
open FunctionAnonymousBinding (scanBody Fresh fresh prepared build Gate)

def interval : ScopeEval.Interval := [[],[]]

structure Inner where
  closure : Bool
  value : Datum
  deriving Lean.ToExpr

def closureValue (ts : Tokens) : Option Datum := do
  let t ← tight (← take [.word "function",.word "foo",.lp,.rp,.lc,.word "return"] ts)
  let (v,[⟨.semi,_⟩,⟨.rc,_⟩]) ← ParameterScope.Read.literal t | none
  return v

def compileEval (s : Text) : Option Inner := do
  guard (s.all fun u => decide (u < 128))
  if let some ⟨⟨"foo",some v⟩,.caller⟩ := ScopeEval.perform false interval s then
    return ⟨false,v⟩
  let ts ← scanBody s
  -- Automatic semicolon insertion at end of input. Accept only a
  -- complete initialized declaration after inserting this one token.
  if let some ⟨"foo",some v⟩ := ScopeEval.Inner.decode (ts ++ [⟨.semi,false⟩]) then
    return ⟨false,v⟩
  return ⟨true,← closureValue ts⟩

inductive Parsed : Text → Inner → Prop where
  | variableDecl :
    ScopeEval.Performed false interval s ⟨⟨"foo",some v⟩,.caller⟩ →
    Parsed s ⟨false,v⟩
  | atEnd :
    s.all (fun u => decide (u < 128)) = true →
    scanBody s = some ts →
    ScopeEval.Inner.Statement (ts ++ [⟨.semi,false⟩]) ⟨"foo",some v⟩ →
    ScopeEval.Instantiated false interval "foo" .caller →
    Parsed s ⟨false,v⟩
  | functionDecl :
    s.all (fun u => decide (u < 128)) = true →
    scanBody s = some ts → closureValue ts = some v →
    ScopeEval.Instantiated false interval "foo" .caller →
    Parsed s ⟨true,v⟩

theorem lexical {s inner} (ok : compileEval s = some inner) : Parsed s inner := by
  obtain ⟨_,allowed,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  · cases rest
    exact .variableDecl (ScopeEval.performed (by assumption))
  · obtain ⟨ts,scan,next⟩ := Assign.bind_some_iff.mp rest
    split at next
    · cases next
      exact .atEnd (ScopeEval.allowed allowed) scan
        (ScopeEval.Inner.decoded (by assumption)) (ScopeEval.instantiated false interval "foo")
    · obtain ⟨v,got,last⟩ := Assign.bind_some_iff.mp next
      cases last
      exact .functionDecl (ScopeEval.allowed allowed) scan got
        (ScopeEval.instantiated false interval "foo")

theorem strict_isolates : ScopeEval.Instantiated true interval "foo" .isolated :=
  .isolated

def body (src : Text) : Option Text := do
  guard (src.all fun u => decide (u < 128))
  let ⟨.str s,_⟩::t ← take [.word "eval",.lp] (← scanBody src) | none
  let t ← tight (← take [.rp,.semi,.word "return"] t)
  let [] ← take [.word "foo",.semi] t | none
  return s

end JsProof.Test262.FunctionEvalDeclaration
