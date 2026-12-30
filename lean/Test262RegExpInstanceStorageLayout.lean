import Test262RegExpInstanceStorageRead

/-! Inlining the helper invocations requires the exact two-stage
descriptor protocol, a dense pair of factories and one bounded do
body. Calls of dynamically compiled functions have separate sites. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open RegExpExec (lastKey)

structure Plan where
  ordinaryLabel : Text
  compiledLabel : Text
  commands : List Command
  threshold : Nat
  deriving Repr, Lean.ToExpr

def dynamicSites : List Command → List Text
  | [] => []
  | .newLiteral (.dynamic code) :: cs => code :: dynamicSites cs
  | _ :: cs => dynamicSites cs

def permitted (p : Plan) : Bool :=
  decide (dynamicSites p.commands = [Assignments.ascii payload,Assignments.ascii payload] ∧
    1 ≤ p.threshold ∧ p.threshold ≤ 2^53)

def before : Program → Option Program
  | .beginData :: .opening :: .snapshot false ::
    .same false .value :: .same false .writable ::
    .same false .enumerable :: .same false .configurable ::
    .reapply .value :: .reapply .writable :: .reapply .enumerable ::
    .reapply .configurable :: .snapshot true ::
    .same true .value :: .same true .writable ::
    .same true .enumerable :: .same true .configurable ::
    .closing :: rest => some rest
  | _ => none

def bodySteps (rev : List Command) : Program → Option (List Command × Nat)
  | [.closing,.endLoop bound] => some (rev.reverse,bound)
  | .command (.newLiteral (.dynamic _)) :: _ => none
  | .command c :: cs => bodySteps (c :: rev) cs
  | _ => none

def exercise (src : Source) (n : Nat) : List Command :=
  [.newLiteral src,.inspect (.number n)]

def after : Program → Option Plan
  | .startChoices lhs :: .ordinary :: .secondChoice rhs :: .factory stored ::
    .beginProbe :: .opening :: .variable :: .expected :: .helper :: .closing ::
    .firstCall a :: .literalCall pat b :: .dynamicCall immediate c ::
    .loop :: .opening :: .selectChoice :: .message :: .selectReceiver ::
    .inspectChoice d :: .closing :: .literalCall other e ::
    .declare :: .repeatOnce :: .opening ::
    .command (.newLiteral (.literal body)) :: rest => do
    let (subsequent,n) ← bodySteps [.newLiteral (.literal body)] rest
    let steps := exercise .empty a ++ exercise (.literal pat) b ++
      exercise (.dynamic immediate) c ++ exercise .empty d ++
      exercise (.dynamic stored) d ++ exercise (.literal other) e
    return ⟨lhs,rhs,steps ++ subsequent,n⟩
  | _ => none

def produced (items : Program) : Option Plan := do
  let lines := items.filter fun i => match i with
    | .trivia => false
    | _ => true
  after (← before lines)

end JsProof.Test262.RegExpInstanceStorage
