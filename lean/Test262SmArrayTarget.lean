import Test262SmArrayTargetInvoke

/-!
Construct an Array through a proxy with an empty handler, then check the expression completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArrayTarget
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

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)


abbrev lex := SmTargetCall.lex

structure Program where
  binding : String
  length : Option Nat
  deriving Lean.ToExpr

def parse (t : Tokens) : Option Program := do
  let (x,t) ← cls (← take [.word "var"] t)
  let t ← finish (← take [.eq,.word "new",.word "Proxy",.lp,.word "Array",.comma,
    .lc,.rc,.rp] t)
  let t ← take [.word "new",.word x,.lp] t
  let (n,t) ← if let some (n,u) := number t then pure (some n,u) else pure (none,t)
  let [] ← finish (← take [.rp] t) | none
  pure ⟨x,n⟩

def lookup (p : Program) (x : String) : Option Nat :=
  if p.binding = x then some 11 else none

def approved (p : Program) :=
  Realm.scriptIdentifier p.binding && decide (size p.length ≤ Arrays.maxLength)

structure Runs (p : Program) : Prop where
  bounded : size p.length ≤ Arrays.maxLength
  fresh : Realm.scriptIdentifier p.binding = true
  named : lookup p p.binding = some 11
  receiver : Get deny heap 8 (key "prototype") (.object 11) heap.nodes.length
    (.normal (.object 4),heap)
  call : Constructed heap 11 4 p.length

theorem approved_iff {p : Program} : approved p = true ↔ Runs p :=
  ⟨fun h => by
    obtain ⟨fresh,small⟩ := Bool.and_eq_true_iff.mp h
    have bound := of_decide_eq_true small
    exact ⟨bound,fresh,by rw [lookup,ite_eq_left rfl],underlying,
      constructed installed proxy_read bound⟩,
   fun r => Bool.and_eq_true_iff.mpr ⟨r.fresh,decide_eq_true r.bounded⟩⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmArrayTarget
