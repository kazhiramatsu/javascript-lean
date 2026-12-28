import Test262BlockRedeclarePost

/-!
Profiles without assertion calls. The entry point still requires complete source recognition and an operational claim about the resulting global object and completion value. The declaration-list result is independently known for all plans by trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockRedeclare
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take)
open FunctionNew.Read (Reader)
open Objects (Object Descriptor)
open Objects.Properties (Applied)
open Completions (Scalar)
open Completions.Flow (Clause chooseCases)

def lex := AsyncFromSync.lexAll

namespace Read

/-- A closing brace licenses ASI in the nested var-only forms. Neither
an initializer nor an arbitrary token between declarations is ignored. -/
def blockList : Nat → Reader Nat
  | 0,_ => none
  | _+1,⟨.rc,_⟩ :: t => some (0,t)
  | fuel+1,⟨.lc,_⟩ :: t => do
    let (n,t) ← blockList fuel t
    let (m,t) ← blockList fuel t
    pure (n+m,t)
  | fuel+1,⟨.word "var",_⟩ :: ⟨.word "f",_⟩ :: t => do
    let (n,t) ← blockList fuel (← AsyncFromSync.finish t)
    pure (n+1,t)
  | _,_ => none

def blocks (inactive : Bool) : Reader Program := fun ts => do
  let (n+1,t) ← blockList 20 ts | none
  pure (if inactive then .dormant n else .blockVar n,t)

def topVars : Nat → Reader Nat
  | 0,_ => none
  | fuel+1,⟨.word "var",_⟩ :: ⟨.word "f",_⟩ :: t => do
    let (n,t) ← topVars fuel (← AsyncFromSync.finish t)
    pure (n+1,t)
  | _+1,t => some (0,t)

def ordinary : Reader Program := fun ts => do
  let (a,t) ← topVars 12 ts
  let t ← take [.word "function",.word "f",.lp,.rp,.lc,.rc] t
  let (b,t) ← topVars 12 t
  pure (.ordinary a b,t)

def switched : Reader Program := fun ts => do
  let t ← take [.lp,.word "true",.rp,.lc] ts
  let (fallback,t) ← match t with
    | ⟨.word "case",_⟩ :: t => do pure (false,← take [.word "true",.colon] t)
    | ⟨.word "default",_⟩ :: t => do pure (true,← take [.colon] t)
    | _ => none
  let t ← take [.word "function",.word "g",.lp,.rp,.lc,.rc,.rc] t
  pure (.branch fallback,t)

def script : Reader Program
  | ⟨.word "switch",_⟩ :: t => switched t
  | ⟨.lc,_⟩ :: t => blocks false t
  | ⟨.word "function",_⟩ :: ⟨.word "x",_⟩ :: t => do
    blocks true (← take [.lp,.rp,.lc] t)
  | ts => ordinary ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

def inspect (strict : Bool) (p : Program) :=
  match evaluate strict p with
  | some s =>
    decide (own s p.name = expected strict p) && decide (result strict p = expectedResult strict p)
  | none => false

theorem inspect_iff (strict : Bool) (p : Program) :
    inspect strict p = true ↔ Trace strict p := by
  constructor
  · exact fun _ => trace strict p
  · intro ok
    rw [inspect,ok.evaluated]
    exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true ok.installed,decide_eq_true ok.output⟩

def check (p : Program) := inspect false p && inspect true p

theorem check_iff {p} : check p = true ↔ ∀ strict, Trace strict p := by
  rw [check,Bool.and_eq_true,inspect_iff,inspect_iff]
  exact ⟨fun ⟨a,b⟩ m => by cases m;exact a;exact b,fun h => ⟨h false,h true⟩⟩

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ ∀ strict, Trace strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      Trace caller p ∧ result caller p = expectedResult caller p := by
  obtain ⟨ts,p,tokens,parsed,h⟩ := ok
  exact ⟨ts,p,tokens,parse_iff.mp parsed,h caller,(h caller).output⟩

end JsProof.Test262.BlockRedeclare
