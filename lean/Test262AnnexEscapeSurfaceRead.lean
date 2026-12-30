import Test262AnnexEscapeSurfaceMeta

/-!
Read both names from the full token stream. Crossed names, unconsumed statements, or an unexpected helper or assertion cannot succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscapeSurface
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open AnnexEscape (Native Signature signature initial binding global deny)

inductive Program where
  | property (k : Native) (w e c : Bool)
  | constructorCheck (k : Native) (expected : Bool)
  deriving Repr, Lean.ToExpr

def Program.kind : Program → Native
  | .property k .. | .constructorCheck k _ => k

abbrev lex := AsyncFromSync.lexAll

def boolean : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def property (k : Native) (ts : Tokens) : Option Program := do
  let name := Lexeme.str (Assignments.ascii k.name)
  let finish : List Lexeme := [.comma,.str (Assignments.ascii "function"),.rp,.semi]
  let get := same ++ [.word "typeof",.word "this"]
  let ts ← take (get ++ [.dot,.word k.name] ++ finish) ts
  let ts ← take (get ++ [.lb,name,.rb] ++ finish) ts
  let ts ← take [.word "verifyProperty",.lp,.word "this",.comma,name,.comma,.lc,
    .word "writable",.colon] ts
  let (w,ts) ← boolean ts
  let (e,ts) ← boolean (← take [.comma,.word "enumerable",.colon] ts)
  let (c,ts) ← boolean (← take [.comma,.word "configurable",.colon] ts)
  let [] ← take [.rc,.rp,.semi] ts | none
  return .property k w e c

def rejected (k : Native) (ts : Tokens) : Option Program := do
  let ts ← take (same ++ [.word "isConstructor",.lp,.word k.name,.rp,.comma]) ts
  let (b,ts) ← boolean ts
  let (_,ts) ← textToken (← take [.comma] ts)
  let [] ← take [.rp,.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp,.arrow,.lc,.word "new",.word k.name,.lp,.str [],.rp,.semi,
    .rc,.rp,.semi] ts | none
  return .constructorCheck k b

def parse (ts : Tokens) : Option Program :=
  property .encode ts <|> property .decode ts <|> rejected .encode ts <|> rejected .decode ts

def approved (property : Bool) : Program → Bool
  | .property _ w e c => property && w && !e && c
  | .constructorCheck _ b => !property && !b

inductive Runs : Bool → Program → Prop where
  | property : Signature k → Checks k → Runs true (.property k true false true)
  | constructorCheck : Signature k → Rejects k → Runs false (.constructorCheck k false)

theorem approved_iff {m p} : approved m p = true ↔ Runs m p := by
  constructor
  · cases p with
    | property k w e c =>
      simp only [approved,Bool.and_eq_true,Bool.not_eq_true']
      rintro ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
      exact .property (signature _) (checks _)
    | constructorCheck k b =>
      simp only [approved,Bool.and_eq_true,Bool.not_eq_true']
      rintro ⟨rfl,rfl⟩
      exact .constructorCheck (signature _) (rejects _)
  · intro run
    cases run <;> rfl

end JsProof.Test262.AnnexEscapeSurface
