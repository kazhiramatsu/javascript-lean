import Test262SmSuperAccessEval

/-!
Both strict and ordinary Scripts retain direct eval semantics. The only syntax error recognized here comes from a parsed SuperProperty in a nested ordinary function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAccess
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)


def approved (_strict : Bool) : Program → Bool
  | .arrow _ true s => decide (decode s = some .empty)
  | .arrow _ false s | .nested s => decide (decode s = some .toString)

def Runs (strict : Bool) : Program → Prop
  | .arrow x false s => Parsed s .toString ∧ Lexical x ∧
      EvalResult.Performs (engine chain) true (site true) (argument s) (heap x)
        (.normal (.object 4)) (heap x)
  | .arrow x true s => Parsed s .empty ∧ Lexical x ∧
      EvalResult.Performs (engine chain) true (site true) (argument s) (heap x)
        (.normal .undef) (heap x) ∧ inherited owner (heap x) = some (.normal (.object 4),heap x)
  | .nested s => Parsed s .toString ∧ Ordinary strict ∧
      EvalResult.Performs (engine (nestedChain strict)) true (site strict) (argument s) localFn
        .syntaxError localFn ∧ ∀ h, Ready h → Checked .syntax h (SmIntrinsicError.next .syntax h)

theorem approved_iff {strict p} : approved strict p = true ↔ Runs strict p := by
  cases p with
  | arrow x after s =>
    cases after
    · exact ⟨fun ok => by
        have parsed := decode_iff.mp (of_decide_eq_true ok)
        exact ⟨parsed,lexical x,arrow_eval parsed x⟩,
      fun ran => decide_eq_true (decode_iff.mpr ran.1)⟩
    · exact ⟨fun ok => by
        have parsed := decode_iff.mp (of_decide_eq_true ok)
        exact ⟨parsed,lexical x,sequence_eval parsed x⟩,
      fun ran => decide_eq_true (decode_iff.mpr ran.1)⟩
  | nested s =>
    exact ⟨fun ok => by
      have parsed := decode_iff.mp (of_decide_eq_true ok)
      exact ⟨parsed,ordinary strict,nested_eval parsed strict,fun _ h => h.checked .syntax⟩,
      fun ran => decide_eq_true (decode_iff.mpr ran.1)⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p

theorem verified {strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved strict p = true) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (loose : approved false p = true) (tight : approved true p = true) :
    ∀ m, Pass m (script m raw) := by
  intro m
  cases m
  · exact verified bind comment tokens parsed loose
  · exact verified bind comment tokens parsed tight

theorem Pass.replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperAccess
