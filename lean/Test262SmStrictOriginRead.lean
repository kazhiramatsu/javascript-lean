import Test262SmStrictLegacy
import Test262EvalResultTransfer

/-!
Parse each outer predicate source independently. Legacy directives and octal literals are decoded again in their own lexical context. The eight-digit bound keeps Number conversion exact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictOrigin
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictSyntax (Probe Request Row Shape Oracle analyze decoded_iff block)
open SmStrictLegacy (Sequence Admissible)
open EvalResult (Site)


abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

structure Program where
  rows : List Row
  arg : Bool
  script : Text
  deriving Lean.ToExpr

def rows : Nat → Tokens → Option (List Row × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if (take [.word "var"] ts).isSome then return ([],ts)
    let (r,t) ← SmStrictSyntax.call ts
    let (rs,t) ← rows n t
    pure (r::rs,t)

def parse (ts : Tokens) : Option Program := do
  let (rs,t) ← rows 24 ts
  let t ← take [.word "var",.word "call_this",.comma,.word "eval_this",.semi,
    .word "function",.word "f",.lp,.word "code",.rp,.lc,
    .word "eval",.lp,.word "code",.rp,.semi,
    .word "call_this",.eq,.word "this",.semi,.rc,
    .word "f",.dot,.word "call",.lp] t
  let (x,t) ← booleanToken t
  let (source,t) ← textToken (← take [.comma] t)
  let [] ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "call_this",.comma,.word "eval_this",.rp,.semi] t | none
  pure ⟨rs,x,source⟩

inductive Via where
  | eval (direct : Bool)
  | create

structure Invocation where
  fromMode : Bool
  route : Via
  source : Text

def read : Shape Invocation := fun m ts => do
  let (route,t) ←
    match ts with
    | ⟨.word "Function",_⟩::more => pure (Via.create,more)
    | ⟨.word "eval",_⟩::more => pure (Via.eval true,more)
    | _ => do
      pure (Via.eval false,← take [.word "var",.word "evil",.eq,.word "eval",
        .semi,.word "evil"] ts)
  let (input,t) ← textToken (← take [.lp] t)
  let [] ← finish (← take [.rp] t) | none
  pure ⟨m,route,input⟩

def Via.input (v : Via) (s : Text) : Text :=
  match v with
  | .eval _ => s
  | .create => block s

def Via.parent (v : Via) (m : Bool) :=
  match v with
  | .eval direct => (Site.mk m direct).strictCaller
  | .create => false

structure Octal where
  own : Bool
  value : Nat

def Octal.body (o : Octal) : Sequence :=
  let lit := Sequence.atom .octal .done
  if o.own then .atom .directive lit else lit

def magnitude (s : Text) : Option Nat := do
  let 48::ds := s | none
  guard (!ds.isEmpty && ds.length ≤ 8 && ds.all (fun u => 48 ≤ u && u ≤ 55))
  pure (ds.foldl (fun n d => n*8 + (d-48)) 0)

def digits (own : Bool) (s : Text) : Option Nat := do
  if own then
    let d := ascii "\"use strict\"; "
    guard (s.take d.length = d)
    return ← magnitude (s.drop d.length)
  magnitude s

def form (seq : Sequence) : Option Bool :=
  match seq with
    | .atom .octal .done => some false
    | .atom .directive (.atom .octal .done) => some true
    | _ => none

def recognize (route : Via) (s : Text) : Option Octal := do
  let seq ← SmStrictLegacy.inner (route.input s)
  let own ← form seq
  pure ⟨own,← digits own s⟩

structure Recognized (v : Via) (s : Text) (o : Octal) : Prop where
  spelling : SmStrictLegacy.Decoded (v.input s) o.body
  exactValue : digits o.own s = some o.value

theorem recognized_iff {v s o} :
    recognize v s = some o ↔ Recognized v s o := by
  constructor
  · intro ok
    obtain ⟨seq,parse,ok⟩ := unpack ok
    obtain ⟨own,shape,ok⟩ := unpack ok
    obtain ⟨n,d,ok⟩ := unpack ok
    cases ok
    have eq : (Octal.mk own n).body = seq := by
      unfold form at shape
      split at shape <;> cases shape <;> rfl
    exact ⟨by rw [eq]; exact SmStrictLegacy.decoded_iff.mp parse,d⟩
  · intro ok
    refine repack (SmStrictLegacy.decoded_iff.mpr ok.spelling) ?_
    obtain ⟨own,n⟩ := o
    cases own
    · exact repack (x:=false) rfl (repack ok.exactValue rfl)
    · exact repack (x:=true) rfl (repack ok.exactValue rfl)

end JsProof.Test262.SmStrictOrigin
