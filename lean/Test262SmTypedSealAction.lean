import Test262SmTypedSealPhase

/-!
Mirror the supported instruction fragment with real property dispatch. Source-level patches omit the value field. TestIntegrityLevel reads the current descriptor, while assertions use Test262 SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSeal
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)
open SmTypedFixed (allocated changed localView local_node backing snap ops count)

open Objects.DataViews (Bytes)
open FunctionNew (deny)
open TypedCtorNew (fresh view nodes)

inductive Command where
  | add
  | prevent
  | define (l : Level)
  | refuse (l : Level)
  | newKey
  | ask (l : Option Level) (expect : Bool)
  deriving Lean.ToExpr

def inspect (s : Phase) (n : Nat) : Option Level → Bool
  | none => !s.locked
  | some level => holds s n level

def query (a : Snapshot) (s : Phase) : Option Level → Option (Outcome Unit Bool)
  | none => (ops a backing).extensible (store s) targetId
  | some level => Integrity.run (ops a backing) (store s) targetId (.check level)

def Command.step (c : Command) (n : Nat) (s : Phase) : Option Phase :=
  match c with
  | .add => if s = start then some extra else none
  | .prevent => some (stop s)
  | .define l => if s = stop extra then some (finalFor l) else none
  | .refuse _ => if 0 < n then some (stop s) else none
  | .newKey => if s.locked then some s else none
  | .ask level expected =>
    if HarnessSelf.equal (flag (inspect s n level)) (flag expected) then some s else none

inductive Effect (a : Snapshot) : Phase → Command → Phase → Prop
  | add : Classified (key "b") .ordinary →
      write start (key "b") item = some (.normal item,store extra) → Effect a start .add extra
  | prevent : Mutation.run (ops a backing) (store s) targetId .prevent =
      some (.normal (.object targetId),store (stop s)) → Effect a s .prevent (stop s)
  | define : (ops a backing).define (store (stop extra)) targetId (key "b")
      (Integrity.patch l added) = some (.normal true,store (finalFor l)) →
      Effect a (stop extra) (.define l) (finalFor l)
  | refuse : 0 < count a →
      Mutation.run (ops a backing) (store s) targetId (.set l) =
        some (.typeError,store (stop s)) → Effect a s (.refuse l) (stop s)
  | newKey : s.locked = true → Classified (key "c") .ordinary →
      write s (key "c") (num 15) = some (.typeError,store s) → Effect a s .newKey s
  | ask : query a s l = some (.normal v,store s) →
      HarnessSelf.equal (flag v) (flag expected) = true → Effect a s (.ask l expected) s

variable {a : Snapshot} {s t : Phase} {c : Command}

theorem queried (id : a.record.id = targetId) (s : Phase) (l : Option Level) :
    query a s l = some (.normal (inspect s (count a) l),store s) := by
  cases l with
  | none => exact extension a s
  | some level => exact tested id s level

theorem action_iff (id : a.record.id = targetId) (fixed : SmTypedFixed.Fixed a backing) :
    c.step (count a) s = some t ↔ Effect a s c t := by
  constructor
  · intro ok
    cases c <;> rw [Command.step] at ok
    case add =>
      split at ok
      next eq => cases eq;cases ok; exact .add (TypedArrayIndex.classified_iff.mp b_ordinary) enters
      next => cases ok
    case prevent => cases ok; exact .prevent (prevented id fixed s)
    case define l =>
      split at ok
      next eq => cases eq;cases ok; exact .define (patched a id l)
      next => cases ok
    case refuse l =>
      split at ok
      next yes => cases ok;exact .refuse yes (refused id fixed yes s l)
      next => cases ok
    case newKey =>
      split at ok
      next yes =>
        cases ok
        refine .newKey yes (TypedArrayIndex.classified_iff.mp c_ordinary) ?_
        cases s with | mk locked k => cases locked; cases yes; exact no_new k
      next => cases ok
    case ask l expected =>
      split at ok
      next same => cases ok; exact .ask (queried id _ l) same
      next => cases ok
  · intro ok
    cases ok with
    | add => rfl
    | prevent => rfl
    | define => rfl
    | refuse yes => rw [Command.step,ite_eq_left yes]
    | newKey yes => rw [Command.step,ite_eq_left yes]
    | ask got same =>
      rw [queried id] at got
      cases got
      rw [Command.step,ite_eq_left same]

end JsProof.Test262.SmTypedSeal
