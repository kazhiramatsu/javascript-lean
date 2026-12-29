import Test262ProxyRevokeCheck
import Test262TemplateValuesLex
import Test262AnnexConflictArgument

/-!
A standalone host Script compiled from one untagged template literal.
The outer scanner supplies raw and cooked values. No substitutions or
escapes are permitted. Scan the actual argument again and require its
whole function body, with the restricted return production intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRevoke
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
open GeneratorMeta (ascii)
open AsyncFromSync (take start textToken)

def lexAll (s : String) : Result Tokens :=
  if (bytes s).any (fun c => c.toNat == 92) then
    reject "proxy-revoke" "unsupported escape"
  else TemplateValues.lex s

theorem scanned {s t} (ok : lexAll s = .ok t) :
    TemplateValues.Scanner.Scanned [] false (bytes s) t := by
  rw [lexAll] at ok
  split at ok
  · cases ok
  · exact TemplateValues.scanned ok

def source (ts : Tokens) : Option Source := do
  let t ← take [.word "var",.word "other",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,.semi] ts
  let t ← take [.word "var",.word "F",.eq,.word "other",.dot,.word "evalScript",.lp,
    .word "template:head"] t
  let (raw,t) ← textToken t
  let (cooked,t) ← textToken t
  guard (raw = cooked)
  let t ← take [.word "template:end",.rp,.semi,.word "assert",.dot,.word "throws",.lp] t
  let other := take [.word "other",.dot,.word "global",.dot] t
  let [] ← take [.word "TypeError",.comma,.word "function",.lp,.rp,.lc,.word "F",.lp,.rp,
    .semi,.rc,.rp,.semi] (other.getD t) | none
  return ⟨cooked,if other.isSome then .other else .caller⟩

def directive := take [.str (ascii "use strict"),.semi]

def inner (ts : Tokens) : Option (Body × Tokens) := do
  let scriptMode := directive ts
  let t ← take [.lp,.word "function",.lp,.rp,.lc] (scriptMode.getD ts)
  let fnMode := directive t
  let t ← take [.word "var",.word "proxyObj",.eq,.word "Proxy",.dot,.word "revocable",.lp,
    .word "function",.lp,.rp,.lc,.rc,.comma,.lc,.rc,.rp,.semi] (fnMode.getD t)
  let t ← take [.word "var",.word "proxy",.eq,.word "proxyObj",.dot,.word "proxy",.semi] t
  let t ← take [.word "var",.word "revoke",.eq,.word "proxyObj",.dot,.word "revoke",.semi] t
  let revoke := take [.word "revoke",.lp,.rp,.semi] t
  let t ← start "return" (revoke.getD t)
  let t ← take [.word "proxy",.lp,.rp,.semi,.rc,.rp] t
  return (⟨scriptMode.isSome,fnMode.isSome,revoke.isSome⟩,t)

def parse (ts : Tokens) : Option Program := do
  let s ← source ts
  let fn ← AnnexConflict.textArgument inner [s.cooked]
  return ⟨s,fn⟩

def Linked (ts : Tokens) (p : Program) :=
  source ts = some p.source ∧ AnnexConflict.Decoded inner [p.source.cooked] p.body

theorem linked {ts p} (ok : parse ts = some p) : Linked ts p := by
  obtain ⟨s,outer,ok⟩ := unpack ok
  obtain ⟨fn,body,ok⟩ := unpack ok
  cases ok
  exact ⟨outer,AnnexConflict.text_sound body⟩

end JsProof.Test262.ProxyRevoke
