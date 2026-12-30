import Test262RegExpStrictResetCall
import Test262RegExpExecArgumentsObserve

/-! The source descriptor and the post-call expectation are separate
inputs. No equality expectation participates in dispatch or in the
decision to throw. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpStrictReset
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open Objects.RegExpReset (Readable Barrier)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open RegExpTemplate (create Created created)
open RegExpExecArguments (read Saw saw)

structure Row where
  letter : Nat
  start : Option Nat
  method : Method
  observed : Option Nat
  deriving Lean.ToExpr

structure Program where
  input : Text
  rows : List Row
  deriving Lean.ToExpr

def Row.stored (r : Row) := Objects.Value.primitive (number (r.start.getD 0))

def observed (h : World) (i : ObjectId) : Option Nat → Bool
  | none => true
  | some n => read h i lastKey (number n)

def Observed (h : World) (i : ObjectId) : Option Nat → Prop
  | none => True
  | some n => Saw h i lastKey (number n)

theorem saw_last (ok : observed h i want = true) : Observed h i want := by
  cases want with
  | none => trivial
  | some => exact saw ok

def step (s : Text) (r : Row) (h : World) : Option World := do
  let (x,t) ← create true [r.letter] [103] h
  let u ← define t x.id r.start
  let w ← invoke x s r.method u r.stored
  if observed w x.id r.observed then some w else none

def Stepped (s : Text) (r : Row) (h w : World) :=
  ∃ x t u, Created true [r.letter] [103] h x t ∧ Defined t x.id r.start u ∧
    Called x s r.method u r.stored w ∧ Observed w x.id r.observed

theorem stepped (ok : step s r h = some w) : Stepped s r h w := by
  obtain ⟨⟨x,t⟩,new,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,lock,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,call,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next yes => cases done; exact ⟨x,t,u,created new,defined lock,called call,saw_last yes⟩
  next => cases done

def execute (s : Text) : List Row → World → Option World
  | [],h => some h
  | r :: rs,h => (step s r h).bind (execute s rs)

inductive Executed (s : Text) : List Row → World → World → Prop where
  | nil : Executed s [] h h
  | cons : Stepped s r h t → Executed s rs t w → Executed s (r :: rs) h w

theorem executed (ok : execute s rs h = some t) : Executed s rs h t := by
  induction rs generalizing h with
  | nil => cases ok; exact .nil
  | cons r rs ih =>
    obtain ⟨u,head,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped head) (ih tail)

def check (p : Program) := (execute p.input p.rows initial).isSome
def Verified (p : Program) := ∃ t, Executed p.input p.rows initial t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p.input p.rows initial with
  | none => rw [hit] at ok; cases ok
  | some t => exact ⟨t,executed hit⟩

end JsProof.Test262.RegExpStrictReset
