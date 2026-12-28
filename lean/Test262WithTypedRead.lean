import Test262WithTypedRun
import Test262AsyncFromSyncSyntax

/-!
The outer Script is always sloppy. The optional strict callback starts with a literal directive, so backslashes are excluded in the source body before tokenization. The body and the final assertion must both consume their complete token streams.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithTyped
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken)
open GeneratorMeta (ascii unpack)

def clean (source : String) : JsProof.Result Tokens :=
  if (bytes source).contains '\\' then JsProof.reject "with" "raw directive required"
  else AsyncFromSync.lexAll source

theorem unescaped {source ts} (ok : clean source = .ok ts) :
    (bytes source).contains '\\' = false ∧ Runtime.Lex.Scanned false false (bytes source) ts := by
  unfold clean at ok
  split at ok
  · cases ok
  · rename_i h
    exact ⟨Bool.eq_false_iff.mpr h,AsyncFromSync.scanned ok⟩

def prepare (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let (count,t) ← numberToken (← take [.word "var",.word "typedArray",.eq,
    .word "new",.word "Int32Array",.lp] ts)
  let (old,u) ← numberToken (← take [.rp,.semi,.word "var",.word "env",.eq,
    .word "Object",.dot,.word "create",.lp,.word "typedArray",.rp,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "env",.comma,
    .str (ascii "NaN"),.comma,.lc,.word "configurable",.colon,.word "true",.comma,
    .word "value",.colon] t)
  let v ← take [.comma,.rc,.rp,.semi,.word "with",.lp,.word "env",.rp,.lc] u
  pure (count,old,v)

def callback : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
   .word "function",.lp,.rp,.lc,.str (ascii "use strict"),.semi]

def observation : List Lexeme :=
  [.rc,.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
   .word "getOwnPropertyDescriptor",.lp,.word "env",.comma,.str (ascii "NaN"),.rp,.comma,
   .word "undefined",.rp,.semi]

def complete (strict : Bool) (ts : Tokens) : Option Nat := do
  let (rhs,t) ← numberToken (← take ((if strict then callback else []) ++
    [.word "NaN",.eq,.lp,.word "delete",.word "env",.dot,.word "NaN",.comma]) ts)
  let [] ← take ([.rp,.semi] ++ (if strict then [.rc,.rp,.semi] else []) ++ observation) t | none
  pure rhs

def parse (ts : Tokens) : Option Program := do
  let (count,old,t) ← prepare ts
  let strict := (take callback t).isSome
  let rhs ← complete strict t
  guard (count ≤ 1024 ∧ old ≤ 1024 ∧ rhs ≤ 1024)
  pure ⟨strict,count,old,rhs⟩

theorem parsed {ts p} (ok : parse ts = some p) : ∃ rest,
    prepare ts = some (p.count,p.old,rest) ∧
    p.strictCallback = (take callback rest).isSome ∧
    complete p.strictCallback rest = some p.rhs ∧
    p.count ≤ 1024 ∧ p.old ≤ 1024 ∧ p.rhs ≤ 1024 := by
  obtain ⟨⟨count,old,t⟩,first,ok⟩ := unpack ok
  obtain ⟨_,act,ok⟩ := unpack ok
  obtain ⟨_,small,ok⟩ := unpack ok
  cases ok
  exact ⟨_,first,rfl,act,ScopeEval.allowed small⟩

end JsProof.Test262.WithTyped
