import Test262WithStrictCode

/-!
Read both source levels exactly. Require an unescaped directive in the nested body after ASCII whitespace. Decode the inner literal only to restrict this profile to the well-formed sloppy example. This static inspection does not invoke the generated function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithStrict
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack)
open AsyncFromSync (take textToken)

def trim : Text → Text
  | [] => []
  | x::xs =>
    if x == 32 || x == 9 || x == 10 || x == 13 then trim xs else x::xs

def whitespace (u : Nat) := u == 32 || u == 9 || u == 10 || u == 13

theorem trimmed (s) : ∃ head, List.all head whitespace = true ∧ s = head ++ trim s := by
  induction s with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    cases h : whitespace x with
    | true =>
      obtain ⟨head,spaces,eq⟩ := ih
      refine ⟨x::head,?_,?_⟩
      · rw [List.all_cons,h,spaces];rfl
      · have keep : trim (x::xs) = trim xs := by rw [trim]; exact ite_eq_left h
        rw [keep]
        exact congrArg (x :: ·) eq
    | false =>
      have stop : trim (x::xs) = x::xs :=
        by rw [trim]; exact ite_eq_right (show ¬whitespace x = true by rw [h]; exact Bool.false_ne_true)
      exact ⟨[],rfl,stop.symm⟩

def scan (s : Text) : Option Tokens := do
  guard (s.all (fun u => u < 128 && u != 47))
  guard ((ScopeEval.Inner.code s).map Char.toNat = s)
  Runtime.Lex.scan false (s.length+1) false (ScopeEval.Inner.code s)

theorem scanned {s ts} (ok : scan s = some ts) :
    (ScopeEval.Inner.code s).map Char.toNat = s ∧
    Runtime.Lex.Scanned false false (ScopeEval.Inner.code s) ts := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,exactText,h⟩ := unpack ok
  exact ⟨ScopeEval.allowed exactText,Runtime.Lex.scan_sound h⟩

def scope : List Lexeme :=
  [.word "var",.word "o",.eq,.lc,.rc,.semi,.word "with",.lp,.word "o",.rp,.lc,.rc,.semi]

def complete (expected : List Lexeme) (ts : Tokens) : Option Unit := do
  let [] ← take expected ts | none
  pure ()

def fragments : Tokens → Option Body
  | ⟨.word "var",_⟩::⟨.word "f1",_⟩::⟨.eq,_⟩::⟨.word "function",_⟩::ts => do
    complete ([.lp,.rp,.lc] ++ scope ++ [.rc]) ts
    pure (.lexical false .scope)
  | ⟨.word "var",_⟩::⟨.word "f1",_⟩::⟨.eq,_⟩::⟨.word "Function",_⟩::⟨.lp,_⟩::ts => do
    let (arg,ts) ← textToken ts
    complete [.rp] ts
    complete scope (← scan arg)
    pure (.literal arg)
  | ts => do
    complete scope ts
    pure .scope

def decode (s : Text) : Option Body := do
  guard (LexicalDynamic.exactDirective (trim s))
  let ts ← scan s
  fragments (← take [.str (ascii "use strict"),.semi] ts)

theorem decoded {s b} (ok : decode s = some b) :
    (∃ head, List.all head whitespace = true ∧ s = head ++ trim s) ∧
    ((trim s).take 13 = ascii "'use strict';" ∨
     (trim s).take 13 = ascii "\"use strict\";") ∧
    (ScopeEval.Inner.code s).map Char.toNat = s ∧
    ∃ ts tail, Runtime.Lex.Scanned false false (ScopeEval.Inner.code s) ts ∧
      take [.str (ascii "use strict"),.semi] ts = some tail ∧ fragments tail = some b := by
  obtain ⟨_,exactToken,ok⟩ := unpack ok
  obtain ⟨ts,nested,ok⟩ := unpack ok
  obtain ⟨tail,took,found⟩ := unpack ok
  exact ⟨trimmed _,LexicalDynamic.directive_iff.mp (ScopeEval.allowed exactToken),
    (scanned nested).1,ts,tail,(scanned nested).2,took,found⟩

end JsProof.Test262.WithStrict
