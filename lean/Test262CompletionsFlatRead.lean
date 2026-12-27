import Test262CompletionsFlat
import Test262GlobalNames

/-!
Simple declaration Scripts accept an optional initial integer
expression followed by one declaration or a nonempty run of semicolons.
The numeric declaration names cannot collide with the harness, eval or
the result variable. All reserved bindings are created before execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions
open AsyncFromSync (take tight)
open GeneratorMeta (unpack)

def prior : Tokens → Option Scalar × Tokens
  | ⟨.number n,_⟩ :: ⟨.semi,_⟩ :: tail =>
    if n ≤ 1000 then (some (.num n),tail) else (none,[])
  | ts => (none,ts)

def testName (x : String) : Bool :=
  let cs := bytes x
  decide (cs.take 9 = bytes "test262id") && !(cs.drop 9).isEmpty &&
    (cs.drop 9).all digit && Realm.available x

def readBinding (style : Storage) : Reader Binding
  | ⟨.word x,_⟩ :: ts => do
    guard (testName x)
    match take [.eq] ts with
    | some more =>
      let (v,tail) ← literal more
      pure (⟨x,some v⟩,tail)
    | none =>
      guard (style ≠ .immutable)
      pure (⟨x,none⟩,ts)
  | _ => none

def bindingRest (k : Storage) : Nat → Tokens → Option (List Binding)
  | _,[⟨.semi,_⟩] => some []
  | n+1,⟨.comma,_⟩ :: tail => do
    let (b,ts) ← readBinding k tail
    return b :: (← bindingRest k n ts)
  | _,_ => none

def bindings (k : Storage) (ts : Tokens) : Option Last := do
  let (b,ts) ← readBinding k ts
  return .bindings k (b :: (← bindingRest k ts.length ts))

def declaration : Tokens → Option Last
  | ⟨.word "var",_⟩ :: ts => bindings .variable ts
  | ⟨.word "let",_⟩ :: ts => bindings .mutable ts
  | ⟨.word "const",_⟩ :: ts => bindings .immutable ts
  | ⟨.word "async",_⟩ :: ts => do
    let [] ← take [.word "function",.word "f",.lp,.rp,.lc,.rc] (← tight ts) | none
    return .factory .asyncFunction "f"
  | ⟨.word "function",_⟩ :: ts => do
    let (k,ts) := match take [.star] ts with
      | some more => (Flavor.generator,more)
      | none => (Flavor.ordinary,ts)
    let [] ← take [.word "f",.lp,.rp,.lc,.rc] ts | none
    return .factory k "f"
  | ⟨.word "class",_⟩ :: ts => do
    let [] ← take [.word "C",.lc,.rc] ts | none
    return .factory .classExpr "C"
  | ⟨.semi,_⟩ :: tail => do
    guard (tail.all fun t => decide (t.lexeme = .semi))
    return .blanks tail.length
  | _ => none

def readFlat (_ : Bool) (ts : Tokens) : Option Flat := do
  let (previous,tail) := prior ts
  return ⟨previous,← declaration tail⟩

def flat : Driver Flat := ⟨readFlat,fun p => p.tail.lexical,Flat.eval⟩

theorem Step.declaration_result {strict w a o t} (ok : Step flat strict w a o t) :
    ∃ ts p, nested a.text = some ts ∧ readFlat strict ts = some p ∧
      o.raw = ⟨.normal,p.prior⟩ ∧ a.expected.datum = (p.prior.getD .undef).datum ∧
      (a.sink = .direct → strict = true ∨ p.tail.lexical = true → t.globals = w.globals) := by
  obtain ⟨ts,p,s,tokenized,parsed,run,_,after⟩ := ok.computation
  have body : p.eval _ = some (o.raw,s) := run
  refine ⟨ts,p,tokenized,parsed,(Flat.completion body).1,?_,?_⟩
  · rw [← ok.agrees,ok.value,Flat.result body]
  · intro inline mode
    rw [after,inline]
    exact (private_environment w s strict p.tail.lexical mode).2

end JsProof.Test262.Completions
