import Test262ForInHeadProgram

/-!
A declaration in the statement is independent of the loop's
binding occurrence. The left operand null and comma must occur
together. The expected values are read from the two assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInHead
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open GeneratorMeta (ascii)
open ForOf.Lexical (atom sameValue assignAtom)
open ForOf (addOne)

def setupNames : Target → List Lexeme
  | .bare | .grouped => [.word "var",.word "x",.semi]
  | .member => [.word "var",.word "x",.eq,.lc,.rc,.semi]
  | _ => []

def target : Target → List Lexeme
  | .declared => [.word "let",.word "x"]
  | .bare => [.word "x"]
  | .grouped => [.lp,.word "x",.rp]
  | .member => [.word "x",.dot,.word "y"]
  | .variable | .again => [.word "var",.word "x"]
  | .letName => [.word "var",.word "let"]
  | .twice => [.word "var",.lb,.word "x",.comma,.word "x",.rb]

def observed : Target → List Lexeme
  | .member => [.word "x",.dot,.word "y"]
  | .letName => [.word "let"]
  | _ => [.word "x"]

def source (lhs : Target) (ts : Tokens) : Option (Subject × Tokens) := do
  let (name,discarded,ts) ← match lhs with
    | .declared | .bare | .variable => do
      let ts ← take [.word "null",.comma] ts
      pure ("key",true,ts)
    | .twice => some ("ab",false,ts)
    | _ => some ("attr",false,ts)
  let (v,ts) ← atom (← take [.lc,.word name,.colon] ts)
  let ts ← take [.rc,.rp,.lc] ts
  let rhs := if discarded then Subject.comma (.primitive .null) (ascii name) v
    else Subject.literal (ascii name) v
  pure (rhs,ts)

def afterHead (lhs : Target) (ts : Tokens) :=
  if let .again := lhs then take [.word "var",.word "x",.semi] ts else some ts

def count (lhs : Target) (ts : Tokens) : Option Program := do
  let ts ← take ([.word "var",.word "iterCount",.eq,.number 0,.semi] ++ setupNames lhs ++
    [.word "for",.lp] ++ target lhs ++ [.word "in"]) ts
  let (input,ts) ← source lhs ts
  let ts ← afterHead lhs ts
  let (x,ts) ← sameValue (observed lhs) none ts
  let (n,[]) ← sameValue [.word "iterCount"] none (← take [.rc] (← addOne "iterCount" ts)) | none
  pure (.compare (.count lhs input) [x,n])

theorem count_shape {lhs ts p} (parsed : count lhs ts = some p) :
    ∃ input x n, p = .compare (.count lhs input) [x,n] := by
  obtain ⟨_,_,h⟩ := Objects.Assign.bind_some_iff.mp parsed
  obtain ⟨⟨input,ts⟩,_,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨_,_,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨⟨x,ts⟩,_,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨_,_,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨_,_,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨⟨n,tail⟩,_,h⟩ := Objects.Assign.bind_some_iff.mp h
  cases tail with
  | nil => cases h; exact ⟨input,x,n,rfl⟩
  | cons => cases h

end JsProof.Test262.ForInHead
