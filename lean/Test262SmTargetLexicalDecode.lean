import Test262SmTargetLexicalRead

/-!
Lex and parse every nested direct eval operand, including a nested no-substitution template. A complete read returns either the current new.target or a closure over it. No unsupported string or exhausted parse bound can justify a SyntaxError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetLexical
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)
open SmTargetCall (target same counter loopHead world proto current expected Rounds)
open CallTarget (Frame getNewTarget)

inductive Expr where
  | read | immediate | closure | nested (source : Text)
  deriving DecidableEq, Lean.ToExpr

inductive ResultKind where | value | closure
  deriving DecidableEq, Lean.ToExpr

def inner (t : Tokens) : Option Expr := do
  if let some u := target t then
    let [] ← finish u | none
    pure .read
  else if let some u := arrow t then
    let [] ← finish (← target u) | none
    pure .closure
  else if let some u := take [.lp] t then
    let [] ← finish (← take [.rp,.lp,.rp] (← target (← arrow u))) | none
    pure .immediate
  else
    let (s,u) ← evalCall "eval" t
    let [] ← finish u | none
    pure (.nested s)

def decode (s : Text) : Option Expr := do
  guard (s.all (fun u => u < 128))
  let cs := SmGeneratorSyntax.code s
  guard (cs.map Char.toNat = s)
  inner (← Numeral.Scanner.Stream.scan piece (s.length+1) false cs)

def Parsed (s : Text) (e : Expr) :=
  s.all (fun u => u < 128) = true ∧
    (SmGeneratorSyntax.code s).map Char.toNat = s ∧
    ∃ ts, Numeral.Scanner.Stream.Scanned piece false (SmGeneratorSyntax.code s) ts ∧
      Numeral.Scanner.Stream.scan piece (s.length+1) false (SmGeneratorSyntax.code s) = some ts ∧
      inner ts = some e

theorem decode_iff {s e} : decode s = some e ↔ Parsed s e := by
  constructor
  · intro ok
    obtain ⟨_,plain,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨ts,scan,body⟩ := unpack ok
    exact ⟨guarded plain,ScopeEval.allowed same,ts,Numeral.Scanner.Stream.sound scan,scan,body⟩
  · rintro ⟨plain,same,ts,_,scan,body⟩
    unfold decode
    rw [plain]
    refine repack (x:=()) rfl ?_
    refine repack (x:=()) ?_ (repack scan body)
    rw [guard,ite_eq_left same];rfl

def kind : Nat → Text → Option ResultKind
  | 0,_ => none
  | n+1,s => do
    match ← decode s with
    | .read | .immediate => pure .value
    | .closure => pure .closure
    | .nested inner => kind n inner

inductive Route : Nat → Text → ResultKind → Prop
  | value : Parsed s .read → Route (n+1) s .value
  | immediate : Parsed s .immediate → Route (n+1) s .value
  | closure : Parsed s .closure → Route (n+1) s .closure
  | nested : Parsed s (.nested sub) → Route n sub k → Route (n+1) s k

theorem kind_iff {n s k} : kind n s = some k ↔ Route n s k := by
  induction n generalizing s k with
  | zero => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | succ n ih =>
    rw [kind]
    constructor
    · intro ok
      obtain ⟨expr,parsed,body⟩ := unpack ok
      have read := decode_iff.mp parsed
      cases expr with
      | read => cases body;exact .value read
      | immediate => cases body;exact .immediate read
      | closure => cases body;exact .closure read
      | nested => exact .nested read (ih.mp body)
    · intro ok
      cases ok with
      | value read | closure read | immediate read => exact repack (decode_iff.mpr read) rfl
      | nested read rest => exact repack (decode_iff.mpr read) (ih.mpr rest)

end JsProof.Test262.SmTargetLexical
