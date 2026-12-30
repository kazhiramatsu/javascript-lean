import Test262GlobalLayerNested
import Test262GlobalLayerArray

/-!
Read the declarations, deletion probes, expected values, property tests and guarded TypeError at their original positions. No deletion profile is accepted under strict code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalLayer
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)

inductive Program where
  | shadow
  | remove (nested : Bool)
  | writes (nested : Bool) (x y z u v checkY checkZ checkV : Nat)
  deriving Repr, Lean.ToExpr

def approved (mode : Option Bool) : Program → Bool
  | .shadow => mode.isNone
  | .remove _ => decide (mode = some false)
  | .writes _ _ y z _ v checkY checkZ checkV =>
      decide (mode = none ∧ y = checkY ∧ z = checkZ ∧ v = checkV)

def required (mode : Option Bool) (strict : Bool) := mode = none ∨ mode = some strict

def Observed (mode : Option Bool) (strict : Bool) (p : Program) : Prop :=
  approved mode p = true ∧ required mode strict ∧
  match p with
  | .shadow => ArrayShadow strict
  | .remove nested => strict = false ∧ Complete strict nested .eliminate
  | .writes nested x y z u v checkY checkZ checkV =>
    Complete strict nested (.assign x y z u v) ∧
    y = checkY ∧ z = checkZ ∧ v = checkV

theorem evaluated (selected : required mode strict) (ok : approved mode p = true) :
    Observed mode strict p := by
  refine ⟨ok,selected,?_⟩
  cases p with
  | shadow => exact arrayShadow strict
  | remove nested =>
    have m : mode = some false := of_decide_eq_true ok
    rw [m] at selected
    have eq := Option.some.inj (selected.resolve_left (by intro h;cases h)).symm
    rw [eq]
    exact ⟨rfl,elimination nested⟩
  | writes nested x y z u v checkY checkZ checkV =>
    obtain ⟨_,e,z,v⟩ := of_decide_eq_true ok
    exact ⟨assignments ..,e,z,v⟩

def flag (prop : String) (result : Bool) :=
  same [.word "descriptor",.dot,.word prop,.comma,.word (if result then "true" else "false")]

def shadow (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "Array",.semi] ts
  let t ← same [.word "Array",.comma,.word "undefined"] t
  let t ← same [.word "typeof",.word "this",.dot,.word "Array",.comma,literal "function"] t
  let t ← take [.word "let",.word "descriptor",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "this",.comma,literal "Array",.rp,.semi] t
  let t ← flag "configurable" true t
  let t ← flag "enumerable" false t
  let [] ← flag "writable" true t | none
  return .shadow

def deleted (name : String) :=
  take [.word "delete",.word name,.semi,.word name,.semi]

def classHead : List Lexeme :=
  [.word "class",.word "test262class",.lc,.rc]

def errors (nested : Bool) (ts : Tokens) : Option Program := do
  let t ← piece nested [.word "let",.word "test262let",.semi] ts
  let t ← deleted "test262let" t
  let t ← piece nested [.word "const",.word "test262const",.eq,.word "null",.semi] t
  let t ← deleted "test262const" t
  let t ← piece nested classHead t
  let [] ← deleted "test262class" t | none
  return .remove nested

def absent (name : String) :=
  same [.word "this",.dot,.word "hasOwnProperty",.lp,literal name,.rp,.comma,.word "false"]

def init (introducer name : String) : Reader Nat := fun ts => do
  Directive.assignment name (← take [.word introducer] ts)

def writes (nested : Bool) (ts : Tokens) : Option Program := do
  let t ← if nested then prevent ts else pure ts
  let (x,t) ← declaration nested (init "let" "test262let") t
  let (y,t) ← Directive.assignment "test262let" t
  let (checkY,t) ← Directive.checkedNumber "test262let" t
  let t ← absent "test262let" t
  let (z,t) ← declaration nested (init "const" "test262const") t
  let (u,t) ← Directive.assignment "test262const" (← caught "TypeError" t)
  let (checkZ,t) ← Directive.checkedNumber "test262const" (← closed t)
  let t ← absent "test262const" t
  let t ← piece nested classHead t
  let (v,t) ← Directive.assignment "test262class" t
  let (checkV,t) ← Directive.checkedNumber "test262class" t
  let [] ← absent "test262class" t | none
  return .writes nested x y z u v checkY checkZ checkV

def parse (ts : Tokens) : Option Program :=
  shadow ts <|> errors false ts <|> errors true ts <|> writes false ts <|> writes true ts

def Pass (mode : Option Bool) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed mode strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) (selected : required mode strict) :
    Pass mode strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated selected ok⟩

theorem Pass.replay (ok : Pass mode strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧
    approved mode p = true ∧ required mode strict := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1,run.2.1⟩

end JsProof.Test262.GlobalLayer
