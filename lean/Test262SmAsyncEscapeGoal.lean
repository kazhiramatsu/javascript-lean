import Test262SmAsyncEscapeLex

/-!
Same-line async heads admit a literal keyword only. Escaping that head cannot start a declaration or method, nor cover an async arrow. The escaped and literal spellings of await both fail the +Await binding check. Omitted semicolons are admitted only at end of input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncEscape
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Shape where
  | declaration | initializer | arrow (assign one : Bool) | method
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Script where
  | uses (plain : Bool) (shape : Shape)
  | reserved (escapedAwait : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def arrow (assign : Bool) : Tokens → Option Shape
  | ⟨.word "x",false⟩::ts | ⟨.lp,false⟩::⟨.word "y",_⟩::⟨.rp,_⟩::ts => do
    let [] ← take ([.arrow,.lc,.rc] ++ if assign then [] else [.semi]) (←tight ts) | none
    pure (.arrow assign true)
  | ⟨.lp,false⟩::⟨.rp,_⟩::ts => do
    let [] ← take ([.arrow,.lc,.rc] ++ if assign then [] else [.semi]) (←tight ts) | none
    pure (.arrow assign false)
  | _ => none

def headed (assign : Bool) : Tokens → Option Shape
  | ⟨.word "function",false⟩::ts => do
    let [] ← take [.word "f",.lp,.rp,.lc,.rc] ts | none
    pure (if assign then .initializer else .declaration)
  | ts => arrow assign ts

def use (assign : Bool) (k : Lexeme) (ts : Tokens) : Option Script := do
  guard (denotes "async" k)
  pure (.uses (keyword "async" k) (←headed assign ts))

def classify : Tokens → Option Script
  | ⟨.lp,_⟩::⟨.lc,_⟩::⟨k,_⟩::⟨.word "x",false⟩::ts => do
    guard (denotes "async" k)
    let [] ← take [.lp,.rp,.lc,.rc,.rc,.rp] ts | none
    pure (.uses (keyword "async" k) .method)
  | ⟨.word "var",_⟩::⟨.word "x",_⟩::⟨.eq,_⟩::⟨k,_⟩::ts => use true k ts
  | [⟨.word "async",_⟩,⟨k,false⟩,⟨.arrow,false⟩,⟨.number 1,_⟩,⟨.semi,_⟩] => do
    guard (denotes "await" k)
    pure (.reserved (decide (k = word "await" true)))
  | ⟨k,_⟩::ts => use false k ts
  | _ => none

def parseText (s : Text) := (rescan s).bind classify

def Parsed (s : Text) (goal : Script) :=
  ∃ ts, rescan s = some ts ∧ Scanned false (ScopeEval.Inner.code s) ts ∧ classify ts = some goal

theorem parsed_iff : parseText s = some goal ↔ Parsed s goal := by
  constructor
  · intro ok
    obtain ⟨ts,read,parsed⟩ := GeneratorMeta.unpack ok
    exact ⟨ts,read,(recovered read).2.2,parsed⟩
  · rintro ⟨ts,read,_,parsed⟩
    exact GeneratorMeta.repack read parsed

inductive Fails : Script → Prop where
  | adjacentFunction : Fails (.uses false .declaration)
  | adjacentInitializer : Fails (.uses false .initializer)
  | nonHead : Fails (.uses false (.arrow assign one))
  | adjacentMethod : Fails (.uses false .method)
  | awaitBinding : Fails (.reserved escapedAwait)

def decode (s : Text) : Option (EvalResult.Decoded Shape) := do
  match ← parseText s with
  | .uses true p => pure (.body false p)
  | _ => pure .syntaxError

theorem failed_iff : decode s = some .syntaxError ↔ ∃ script, Parsed s script ∧ Fails script := by
  constructor
  · intro ok
    obtain ⟨goal,read,ok⟩ := GeneratorMeta.unpack ok
    refine ⟨_,parsed_iff.mp read,?_⟩
    cases goal with
    | reserved => exact .awaitBinding
    | uses plain p =>
      cases plain
      · cases p
        · exact .adjacentFunction
        · exact .adjacentInitializer
        · exact .nonHead
        · exact .adjacentMethod
      · cases ok
  · rintro ⟨goal,parsed,bad⟩
    exact GeneratorMeta.repack (parsed_iff.mpr parsed) (by cases bad <;> rfl)

theorem allowed (ok : Parsed s (.uses true shape)) : decode s = some (.body false shape) :=
  GeneratorMeta.repack (parsed_iff.mpr ok) rfl

theorem unknown (bad : parseText s = none) : decode s = none := by
  simp only [decode,bad,Option.bind_eq_bind,Option.bind_none]

def checkPair (s : Text) :=
  match parseText (replace s raw),parseText (replace s escaped) with
  | some (.uses true a),some (.uses false b) => decide (a = b)
  | _,_ => false

def Paired (s : Text) :=
  Strings.Replacement.Replaced .once s mark raw (replace s raw) ∧
  Strings.Replacement.Replaced .once s mark escaped (replace s escaped) ∧
  ∃ p, Parsed (replace s raw) (.uses true p) ∧ Parsed (replace s escaped) (.uses false p)

theorem pair_iff : checkPair s = true ↔ Paired s := by
  constructor
  · unfold checkPair
    split
    · rename_i a b first second
      intro yes
      cases of_decide_eq_true yes
      exact ⟨replaced _ _,replaced _ _,a,parsed_iff.mp first,parsed_iff.mp second⟩
    · intro no;cases no
  · rintro ⟨_,_,p,good,bad⟩
    rw [checkPair,parsed_iff.mpr good,parsed_iff.mpr bad]
    exact decide_eq_true rfl

end JsProof.Test262.SmAsyncEscape
