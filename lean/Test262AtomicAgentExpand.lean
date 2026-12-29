import Test262AtomicAgentLex

/-!
A closed Script context for interpolated worker source. Only previously declared constants can appear in substitutions. Each splice contributes its primitive ToString, including the distinction between BigInt and a string ending in n.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

open TemplateValues.Read (segment)
open AsyncFromSync (take)

inductive Context where
  | plain | decimal | literalBig | asBig | small
  deriving Repr, DecidableEq, Lean.ToExpr

def Context.bind (env : Context) (name : String) : Option Text :=
  match name with
  | "RUNNING" => some (ascii "1")
  | "value" =>
    match env with
    | .decimal | .asBig => some (ascii "42")
    | .literalBig => some (ascii "42n")
    | _ => none
  | "TIMEOUT" => if env = .small then some (ascii "200") else none
  | _ => none

theorem substitutions :
    NumberText.render (.ofNat 1) = some (ascii "1") ∧
    NumberText.render (.ofNat 42) = some (ascii "42") ∧
    NumberText.render (.ofNat 200) = some (ascii "200") ∧
    BigIntRadix.Spells 10 42 (ascii "42") :=
  ⟨by kernel_rfl,render_number,by kernel_rfl,render_integer⟩

def host (method : String) :=
  take [.word "$262",.dot,.word "agent",.dot,.word method,.lp]

def header : Read Context
  | ⟨.word "var",_⟩::t => do
    pure (.decimal,← take [.word "value",.eq,.number 42,.semi] t)
  | ⟨.word "const",_⟩::⟨.word "value",_⟩::t => do
    match ← take [.eq] t with
    | ⟨.number 42,_⟩::rest => pure (.decimal,← take [.semi] rest)
    | ⟨.word "42n",_⟩::rest => pure (.asBig,← take [.semi] rest)
    | rest => pure (.literalBig,← take [.str (ascii "42n"),.semi] rest)
  | ⟨.word "const",_⟩::⟨.word "TIMEOUT",_⟩::t => do
    let t ← take [.eq,.word "$262",.dot,.word "agent",.dot,.word "timeouts"] t
    pure (.small,← take [.dot,.word "small",.semi] t)
  | t => some (.plain,t)

def expand (env : Context) : Nat → Bool → Read Text
  | 0,_,_ => none
  | n+1,head,t => do
    let ((s,stop),tail) ← segment head t
    let chunk ← s.cooked
    match stop with
    | .final => pure (chunk,tail)
    | .hole =>
      let ⟨.word name,_⟩::tail := tail | none
      let value ← env.bind name
      let (more,rest) ← expand env n false tail
      pure (chunk ++ (value ++ more),rest)

inductive Expanded (env : Context) : Bool → Tokens → Text → Tokens → Prop where
  | done : segment head t = some ((s,.final),rest) → s.cooked = some chunk →
      Expanded env head t chunk rest
  | next : segment head t = some ((s,.hole),⟨.word name,line⟩::tail) →
      s.cooked = some chunk → env.bind name = some value →
      Expanded env false tail more rest →
      Expanded env head t (chunk ++ (value ++ more)) rest

theorem expanded (ok : expand env fuel head t = some (code,rest)) :
    Expanded env head t code rest := by
  induction fuel generalizing head t code rest with
  | zero => cases ok
  | succ fuel ih =>
    rw [expand] at ok
    obtain ⟨⟨⟨s,k⟩,tail⟩,step,ok⟩ := unpack ok
    obtain ⟨chunk,cooked,ok⟩ := unpack ok
    cases k with
    | final => cases ok; exact .done step cooked
    | hole =>
      dsimp only at ok
      split at ok
      next name line tail =>
        obtain ⟨value,bind,ok⟩ := unpack ok
        obtain ⟨⟨more,remaining⟩,nested,ok⟩ := unpack ok
        cases ok
        exact .next step cooked bind (ih nested)
      next => cases ok

end JsProof.Test262.AtomicAgent
