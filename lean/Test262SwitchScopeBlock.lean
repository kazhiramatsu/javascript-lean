import Test262SwitchScopeCell

/-!
The discriminant runs under the surrounding scope. Only then is the lexical case-block environment created. The selector and every clause body use the same site. The enclosing sequence always resumes at the root. A comma expression returns its final term, or the fresh closure identity when there is no final term.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScope
open Values (Text Datum)
open GeneratorMeta (strict unpack repack)
abbrev V := Objects.Value

inductive Expr where
  | literal (v : Datum)
  | save (source : Option Text) (name : String) (last : Option Datum)
  deriving Lean.ToExpr

def before (site : Site) : Option Text → Store → Option Store
  | none,s => some s
  | some code,s => direct site code s

def Expr.eval (site : Site) : Expr → Store → Option (V × Store)
  | .literal d,s => some (.primitive d,s)
  | .save source name last,s => do
    let t ← before site source s
    let value := match last with
      | some v => Objects.Value.primitive v
      | none => Objects.Value.object t.saved.length
    pure (value,t.capture name site)

theorem Expr.eval_before {site source name last s v t}
    (ok : Expr.eval site (.save (some source) name last) s = some (v,t)) :
    ∃ x, ScopeEval.Performed false site.interval source ⟨⟨"x",some x⟩,.caller⟩ ∧
      t.outer = x ∧ t.call name = t.fetch site.chain := by
  obtain ⟨u,hit,eq⟩ := unpack ok
  obtain ⟨x,good,rfl⟩ := performed hit
  cases eq
  exact ⟨x,good,rfl,address ..⟩

def selector (site : Site) (input : V) : CaseBlock.Selector Store Expr V := fun e s => do
  let (v,t) ← e.eval site s
  pure (.ok (strict input v),t)

inductive Stmt where
  | save (name : String)
  | letX (d : Datum)
  | varX (d : Datum)
  | varF
  deriving Lean.ToExpr

def Stmt.eval (site : Site) : Stmt → Store → Option (Option V × Store)
  | .save name,s => some (some (.object s.saved.length),s.capture name site)
  | .letX d,s => do
    let .lexical i := site | none
    guard (i < s.next && (lookup i s.slots).isNone)
    pure (none,s.initialize i d)
  | .varX d,s => do
    let .block := site | none
    pure (none,s.write d)
  | .varF,s => some (none,s)

def sequence (site : Site) : List Stmt → Option V → TryFlow.Action Store V
  | [],prior,s => some (.normal prior,s)
  | a::rest,prior,s => do
    let (v,t) ← a.eval site s
    sequence site rest (v.or prior) t

def body (site : Site) (xs : List Stmt) := sequence site xs none

abbrev Clause := CaseBlock.Clause Expr (List Stmt)

structure Block where
  lexical : Bool
  discriminant : Expr
  cs : List Clause
  deriving Lean.ToExpr

def Block.evaluate (b : Block) (s : Store) : Option (TryFlow.Outcome Store V) := do
  let (value,t) ← b.discriminant.eval .global s
  let (site,u) := t.openBlock b.lexical
  CaseBlock.run .undef (selector site value) (body site) b.cs u

def Executed (b : Block) (s : Store) (out : TryFlow.Outcome Store V) : Prop :=
  ∃ v t site u, b.discriminant.eval .global s = some (v,t) ∧
    t.openBlock b.lexical = (site,u) ∧
    CaseBlock.Execution .undef (selector site v) (body site) b.cs u out

theorem evaluate_iff {b : Block} {s out} :
    b.evaluate s = some out ↔ Executed b s out := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,first,ok⟩ := unpack ok
    cases h : t.openBlock b.lexical with
    | mk site u =>
      refine ⟨v,t,site,u,first,h,CaseBlock.run_iff.mp ?_⟩
      change (let (site,u) := t.openBlock b.lexical
              CaseBlock.run .undef (selector site v) (body site) b.cs u) = some out at ok
      rw [h] at ok
      exact ok
  · rintro ⟨v,t,site,u,first,next,exec⟩
    refine repack first ?_
    change (let (site,u) := t.openBlock b.lexical
            CaseBlock.run .undef (selector site v) (body site) b.cs u) = some out
    rw [next]
    exact CaseBlock.run_iff.mpr exec

theorem order {source name last cs lexical s out}
    (exec : Executed ⟨lexical,.save source name last,cs⟩ s out) :
    ∃ v, ∃ t : Store, ∃ site u,
      t.call name = some t.outer ∧
      t.openBlock lexical = (site,u) ∧
      CaseBlock.Execution .undef (selector site v) (body site) cs u out := by
  obtain ⟨v,t,site,u,first,entered,rest⟩ := exec
  obtain ⟨w,_,lastEq⟩ := unpack first
  cases lastEq
  exact ⟨_,_,site,u,address w name .global,entered,rest⟩

end JsProof.Test262.SwitchScope
