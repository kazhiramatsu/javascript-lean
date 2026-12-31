import Test262FunctionFinallyReturnIteration

/-! The syntax tree represents nested protected blocks and their continuations. The static environment checks every abrupt target even when another abrupt operation would mask the transfer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)

inductive Statement where
  | empty
  | ret (n : Nat)
  | raise (n : Nat)
  | stop (named : Bool)
  | skip
  | cleanup (body finalizer : Statement)
  | handle (body : Statement)
  | once (body : Statement)
  | marked (body : Statement)
  deriving Lean.ToExpr

def Statement.valid (loop label : Bool) : Statement → Bool
  | .stop b => if b then label else loop
  | .skip => loop
  | .cleanup a b => a.valid loop label && b.valid loop label
  | .handle a => a.valid loop label
  | .once a => a.valid true label
  | .marked a => !label && a.valid loop true
  | _ => true

def value (n : Nat) := Datum.number (.ofNat n)

def run : Statement → Exit
  | .empty => .normal none
  | .ret n => .returned (value n)
  | .raise n => .thrown (value n)
  | .stop b => .stop (if b then some "L" else none) none
  | .skip => .next none none
  | .cleanup a b => finish (run a) (run b)
  | .handle a => swallow (run a)
  | .once a => complete (run a)
  | .marked a => leave (run a)

inductive Executed : Statement → Exit → Prop
  | empty : Executed .empty (.normal none)
  | ret {n} : Executed (.ret n) (.returned (value n))
  | raise {n} : Executed (.raise n) (.thrown (value n))
  | stop {b} : Executed (.stop b) (.stop (if b then some "L" else none) none)
  | skip : Executed .skip (.next none none)
  | cleanup {a b x y r} : Executed a x → Executed b y →
      Execution .undef (pureAction x) none (some (pureAction y)) () (r,()) →
        Executed (.cleanup a b) r
  | handle {a x r} : Executed a x →
      Execution .undef (pureAction x) (some ignoreError) none () (r,()) →
        Executed (.handle a) r
  | once {a x r n} : Executed a x → TryLoop.Trace (loop x) n false .undef () (r,()) →
      Executed (.once a) r
  | marked {a x} : Executed a x → Executed (.marked a) (leave x)

end JsProof.Test262.FunctionFinallyReturn
