import Test262HarnessGlobalRun

/-!
Both callers are Scripts. The dynamic function in the first include has no strict directive of its own. The second include probes the exact well-known intrinsic table without exposing it as a global object property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessGlobal
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

namespace Decode

def query (ts : Tokens) : Option (Query × Tokens) := do
  let (name,t) ← textToken (← take [.word "getWellKnownIntrinsicObject",.lp] ts)
  let t ← take [.rp] t
  if name = ascii Query.array.name then return (.array,t)
  if name = ascii Query.hidden.name then return (.hidden,t)
  if name = ascii Query.absent.name then return (.absent,t)
  none

def bad (ts : Tokens) : Option (Query × Tokens) := do
  let (q,t) ← query (← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
      .word "function",.lp,.rp,.lc] ts)
  pure (q,← take [.semi,.rc,.rp,.semi] t)
end Decode

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "var",.word "gO",.eq,.word "fnGlobalObject",.lp,.rp,.semi,
      .word "assert",.lp,.word "typeof",.word "gO",.same] ts then
    let (s,t) ← textToken t
    let [] ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
      .word "gO",.comma,.word "this",.rp,.semi] t | none
    return .thisObject s
  let (a,t) ← Decode.query (← take [.word "var",.word "intrinsicArray",.eq] ts)
  let (b,t) ← Decode.bad (← take [.semi,.word "assert",.lp,.word "Object",.dot,.word "is",.lp,
    .word "Array",.comma,.word "intrinsicArray",.rp,.rp,.semi] t)
  let (c,[]) ← Decode.bad t | none
  pure (.intrinsic a b c)

def approved : Helper → Program → Bool
  | .thisObject,.thisObject typ => decide (typ = ascii "object")
  | .intrinsic,.intrinsic a b c => present a && (reason b).isSome && (reason c).isSome
  | _,_ => false

def Runs : Helper → Program → Prop
  | .thisObject,.thisObject typ => ∀ strict, GlobalRun strict typ
  | .intrinsic,.intrinsic a b c => TableRun a b c
  | _,_ => False

theorem approved_iff : approved helper p = true ↔ Runs helper p := by
  cases helper <;> cases p
  · rw [approved,decide_eq_true_eq,Runs]
    exact ⟨fun same strict => (global_iff strict).mpr same,
      fun ok => (global_iff false).mp (ok false)⟩
  · exact ⟨(fun e => by cases e), (fun e => False.elim e)⟩
  · exact ⟨(fun e => by cases e), (fun e => False.elim e)⟩
  · exact table_iff

def Pass (helper : Helper) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs helper p

theorem verified {helper : Helper} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.HarnessGlobal
