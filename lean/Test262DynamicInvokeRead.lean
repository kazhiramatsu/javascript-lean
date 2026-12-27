import Test262DynamicInvokeScan

/-!
Consume one or more assert.throws statements, requiring a TypeError and a direct unparenthesized import call in each arrow body. Ordinary literal arguments, the empty spread and a tagged template have separate evaluation rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicInvoke.Read
open Values
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take)
open DynamicSyntax.Read (arrow)

def args : Tokens → Option (Arguments × Tokens)
  | ⟨.word "``",_⟩ :: ⟨.str h,_⟩ :: t => some (.template h none,t)
  | ⟨.word "`$`",_⟩ :: ⟨.str h,_⟩ :: ⟨.number n,_⟩ :: ⟨.str b,_⟩ :: t =>
    some (.template h (some (.ofNat n,b)),t)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => some (.numbers [],t)
  | ⟨.lp,_⟩ :: ⟨.number n,_⟩ :: ⟨.rp,_⟩ :: t
  | ⟨.lp,_⟩ :: ⟨.number n,_⟩ :: ⟨.comma,_⟩ :: ⟨.rp,_⟩ :: t =>
    some (.numbers [.ofNat n],t)
  | ⟨.lp,_⟩ :: ⟨.number n,_⟩ :: ⟨.comma,_⟩ :: ⟨.number m,_⟩ :: ⟨.rp,_⟩ :: t =>
    some (.numbers [.ofNat n,.ofNat m],t)
  | ⟨.lp,_⟩ :: ⟨.word "...",_⟩ :: ⟨.lb,_⟩ :: ⟨.rb,_⟩ :: ⟨.rp,_⟩ :: t => some (.spreadEmpty,t)
  | _ => none

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let ⟨.str text,_⟩ :: t ← take [.lc,.word "import",.lp] (← arrow t) | none
  let (a,t) ← args (← take [.rp] t)
  let t ← take [.semi,.rc] t
  let t := match t with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: more => more
    | _ => t
  return (⟨text,a⟩,← take [.rp,.semi] t)

def script : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts@(_ :: _) => do
    let (p,t) ← probe ts
    let rest ← script n t
    return p :: rest

inductive Statements : Tokens → List Probe → Prop where
  | done : Statements [] []
  | next : probe ts = some (p,t) → Statements t ps → Statements ts (p :: ps)

theorem statements {n ts ps} (ok : script n ts = some ps) : Statements ts ps := by
  induction n generalizing ts ps with
  | zero =>
    cases ts with
    | nil => cases ok; exact .done
    | cons => cases ok
  | succ n ih =>
    cases ts with
    | nil => cases ok; exact .done
    | cons tok ts =>
      rw [script] at ok
      obtain ⟨⟨p,t⟩,first,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨rest,next,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      cases ok
      exact .next first (ih next)

def decode (source : String) : Option (List Probe) := do
  let ts ← Scan.tokens false source
  script ts.length ts

structure Parsed (strict : Bool) (source : String) (ps : List Probe) : Prop where
  nonempty : ps ≠ []
  sourceTokens : ∃ ts, Scan.tokens strict source = some ts ∧
    Scan.Scanned true (bytes source) ts ∧ Statements ts ps

theorem parsed {source ps} (ok : decode source = some ps) (ne : ps ≠ []) (strict : Bool) :
    Parsed strict source ps := by
  obtain ⟨ts,tokens,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  exact ⟨ne,ts,(Scan.same strict source).trans tokens,Scan.complete tokens,statements ok⟩

end JsProof.Test262.DynamicInvoke.Read
