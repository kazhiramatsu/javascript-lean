import Test262SmAwaitParamsRun
import Test262TemplateValuesLex

/-!
Generate the exact ASCII spelling of the admitted arrow expression, including the contiguous await/r/g and rest marker. The parse of an ordinary arrow parameter depends on its host's Await grammar parameter even if the host has a separate, enclosing default argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitArrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open SmAwaitParams (Flavor Goal Code Legal Store)

inductive Expr where
  | ratio (forced : Bool)
  | rest (forced first : Bool)
  | inner (forced : Bool) (next : Expr)
  deriving Repr, Lean.ToExpr

def opening (forced : Bool) := ascii (if forced then "async(" else "(")
def name (nested : Bool) := ascii (if nested then "b" else "a")

def Expr.text (nested : Bool) : Expr → Text
  | .ratio a => opening a ++ name nested ++ ascii " = await/r/g) => {}"
  | .rest a first => opening a ++ (if first then name nested ++ ascii ", " else []) ++
      ascii "...await) => {}"
  | .inner a e => opening a ++ name nested ++ ascii " = " ++ e.text true ++ ascii ") => {}"

def arrowFlavor (a : Bool) : Flavor := if a then .asyncArrow else .arrow

def Expr.tree : Expr → Goal
  | .ratio a => .formal (arrowFlavor a) (.leaf .ratio)
  | .rest a _ => .formal (arrowFlavor a) (.leaf .rest)
  | .inner a e => .formal (arrowFlavor a) e.tree

def Expr.forces : Expr → Bool
  | .ratio a | .rest a _ => a
  | .inner a e => a || e.forces

theorem Expr.parameter (e : Expr) (a p) :
    e.tree.allowed a p = !(a || e.forces) := by
  induction e generalizing a p with
  | ratio b | rest b _ => cases b <;> cases a <;> rfl
  | inner b g ih =>
    rw [Expr.tree,Goal.allowed,ih,Expr.forces]
    cases b <;> cases a <;> rfl

theorem Expr.criterion (e : Expr) (a p) :
    Legal a p e.tree ↔ a = false ∧ e.forces = false := by
  rw [←SmAwaitParams.allowed_iff,e.parameter,Bool.not_eq_true',Bool.or_eq_false_iff]

def finishArrow (ts : Tokens) : Option Tokens := do
  let rest ← take [.rp] ts
  take [.arrow,.lc,.rc] (← tight rest)

def arrow : Nat → Bool → Tokens → Option (Expr × Tokens)
  | 0,_,_ => none
  | n+1,nested,tokens => do
    let (a,ts) ← match tokens with
      | ⟨.word "async",_⟩::⟨.lp,false⟩::rest => some (true,rest)
      | ⟨.lp,_⟩::rest => some (false,rest)
      | _ => none
    let x := Lexeme.word (if nested then "b" else "a")
    if let some rest := take [x,.eq] ts then
      if let some tail := take [.word "await",.word "/",.word "r",.word "/",.word "g"] rest then
        pure (.ratio a,←finishArrow tail)
      else
        let (inner,tail) ← arrow n true rest
        pure (.inner a inner,←finishArrow tail)
    else
      let before := take [x,.comma] ts
      let rest ← take [.word "...",.word "await"] (before.getD ts)
      pure (.rest a before.isSome,←finishArrow rest)

def expression (src : Text) : Option Expr := do
  let cs := ScopeEval.Inner.code src
  let ts ← TemplateValues.Scanner.scan (cs.length+1) [] false cs
  let (e,[]) ← arrow (ts.length+1) false ts | none
  guard (e.text false = src)
  pure e

theorem original {src e} (read : expression src = some e) :
    e.text false = src ∧ ∃ ts, TemplateValues.Scanner.Scanned [] false
      (ScopeEval.Inner.code src) ts ∧ arrow (ts.length+1) false ts = some (e,[]) := by
  obtain ⟨ts,scanned,ok⟩ := GeneratorMeta.unpack read
  obtain ⟨⟨x,t⟩,parsed,ok⟩ := GeneratorMeta.unpack ok
  cases t with
  | cons => cases ok
  | nil =>
    obtain ⟨_,bound,eq⟩ := GeneratorMeta.unpack ok
    cases eq
    exact ⟨ScopeEval.allowed bound,ts,TemplateValues.Scanner.scan_sound scanned,parsed⟩

def before (asyncFn param : Bool) := (if asyncFn then ascii "async " else []) ++
  ascii (if param then "function f(x = " else "function f() { ")

def after (param : Bool) := ascii (if param then ") { }" else " }")

def scriptText (e : Expr) (asyncFn param : Bool) :=
  before asyncFn param ++ e.text false ++ after param

def kind (asyncFn : Bool) : Flavor := if asyncFn then .asynchronous else .ordinary

def wrapper (e : Expr) (asyncFn param : Bool) : Code :=
  ⟨.declaration,if param then .formal (kind asyncFn) e.tree else .body (kind asyncFn) e.tree⟩

theorem valid (e : Expr) (a p : Bool) :
    (wrapper e a p).valid = !(a || e.forces) := by
  cases p <;> cases a <;> simp only [SmAwaitParams.Code.valid,wrapper,kind,Goal.allowed,
    Bool.false_eq_true,↓reduceIte,Expr.parameter,Flavor.parameter,Flavor.asyncBody]

end JsProof.Test262.SmAwaitArrow
