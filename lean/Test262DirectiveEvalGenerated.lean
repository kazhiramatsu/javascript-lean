import Test262DirectiveEvalResults
import ObjectDynamicFunction

/-!
One simple formal parameter and a complete generated body. Strictness
starts afresh in the Function constructor. The direct eval then inherits
that body mode. A thrown syntax error skips all later assignments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveEval
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number leading active_iff textMessage)
open EvalResult (Site Decoded Engine Performs perform perform_iff)



def evalCall (ts : Tokens) : Option (Text × Tokens) := do
  let (src,t) ← string (← take [.word "eval",.lp] ts)
  return (src,← take [.rp,.semi] t)

structure Generated where
  code : Body
  src : Text
  later : Option Nat
  deriving Repr, Lean.ToExpr

def bodyTokens (ts : Tokens) : Option Generated := do
  let (head,t) ← leading ts
  let (src,t) ← evalCall t
  let (middle,t) ← leading t
  if t.isEmpty then return ⟨head ++ .other :: middle,src,none⟩
  let (m,t) ← Directive.assignment "anotherVariable" t
  let (late,[]) ← leading t | none
  return ⟨head ++ (.other :: (middle ++ .other :: late)),src,some m⟩

def readFunction (v : Text) : Option Generated := do
  bodyTokens (← WhiteLex.fromText v)

def identity : DynamicFunction.Action Unit Unit Text Text := fun _ x => some (.ok x,())

def Created (v : Text) (g : Generated) :=
  DynamicFunction.Prepared identity identity () [[97],v] (.ok ⟨[97],v⟩,()) ∧
  v.all WhiteLex.bmp = true ∧
  ∃ ts, WhiteLex.Scanned false (v.flatMap LiteralSpace.utf8) ts ∧
    bodyTokens ts = some g

theorem created (ok : readFunction v = some g) : Created v g := by
  obtain ⟨ts,scan,body⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨bmp,steps⟩ := WhiteLex.nested scan
  exact ⟨DynamicFunction.prepare_iff.mp rfl,bmp,ts,steps,body⟩

def Generated.mode (g : Generated) (_creator : Bool) := localMode g.code

theorem independent (g : Generated) (first second : Bool) :
    g.mode first = g.mode second := rfl

theorem strict_generated (g : Generated) (creator : Bool) (i : Inner) :
    effective (g.mode creator) i.code = true ↔ Directive.Active g.code ∨ Directive.Active i.code := by
  rw [Directive.strict_iff,Generated.mode,Directive.active_iff]

def after (n : Nat) (last : Option Nat) :=
  match last with
  | none => inserted n
  | some m => (inserted n).put lastKey (.fresh (number m))

def finish (g : Generated) (t : Object) : Option Object :=
  match g.later with
  | none => some t
  | some m => LexicalDynamic.put t lastKey (number m)

theorem writes_after (n : Nat) (g : Generated) :
    finish g (inserted n) = some (after n g.later) ∧
    (after n g.later).own pubKey = some (.fresh (number n)) ∧
    (after n g.later).own lastKey = g.later.map (fun m => .fresh (number m)) ∧
    (after n g.later).own extraKey = none := by
  obtain ⟨_,_,k⟩ := g
  cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- The nested eval is reached only after construction. A normal call
falls off the end of the generated body, discarding the expression value. -/
def call (creator : Bool) (g : Generated) : Option (EvalResult.Completion × Object) := do
  match ← invoke (g.mode creator) true g.src initial with
  | (.normal _,t) => return (.normal .undef,← finish g t)
  | (.syntaxError,t) => return (.syntaxError,t)
  | _ => none

theorem invoked {g : Generated} {i : Inner} (creator : Bool)
    (read : readInner true g.src = some i) :
    call creator g = some
      (if effective (g.mode creator) i.code then (.syntaxError,initial)
       else (.normal .undef,after i.n g.later)) := by
  cases mode : effective (g.mode creator) i.code with
  | true =>
    rw [call,(rejected read mode initial).2];rfl
  | false =>
    rw [call,(completed read mode).2]
    change (finish g (inserted i.n)).bind _ = _
    rw [(writes_after i.n g).1];rfl

end JsProof.Test262.DirectiveEval
