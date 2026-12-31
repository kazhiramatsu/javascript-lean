import Test262FunctionCallVectorsObserve

/-! Each projected call owns its this binding and its arguments object. The target is an ordinary function with no parameters. Only the one pre-existing identity can escape between probes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def enabled (_ : Store) (i : ObjectId) := i == target

def body (strict : Bool) (p : Probe) : FunctionDispatch.Invoke DescriptorScripts.State :=
  fun h _ arg vs => do
    let (v,s) ← ArrayCallback.bindThis box globalId strict h arg
    guard (decide (vs.length ≤ Arrays.maxLength))
    guard (← observe s v p)
    guard (p.args.test vs)
    return (.normal .undef,s)

def Successful (strict : Bool) (p : Probe) (h : Store) (arg : V) (vs : List V) (s : Store) :=
  ∃ v, ArrayCallback.BindsThis box globalId h strict arg v s ∧
    Observed s v p ∧ ArgumentScripts.aliases 0 [] vs = [] ∧
    (ArgumentLengthView.actual strict vs).own lengthKey = some (Arguments.size vs.length) ∧
    Passed strict vs p.args

theorem confirmed {strict p h i arg vs s}
    (ok : body strict p h i arg vs = some (.normal .undef,s)) :
    Successful strict p h arg vs s := by
  obtain ⟨⟨v,t⟩,bound,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨room,tail⟩ := DescriptorScripts.guard_then.mp rest
  obtain ⟨yes,got,test⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨identity,more⟩ := DescriptorScripts.guard_then.mp test
  obtain ⟨counts,done⟩ := DescriptorScripts.guard_then.mp more
  cases done
  cases identity
  exact ⟨v,ArrayCallback.bindThis_iff.mp bound,observed got,ArgumentLengthView.no_mapping _,
    ArgumentLengthView.length ..,passed strict (of_decide_eq_true room) counts⟩

def noList : FunctionDispatch.ListFrom DescriptorScripts.State := fun _ _ => none

def performs (strict : Bool) (p : Probe) (arg : V) (q : FunctionDispatch.Request) : Bool :=
  match FunctionDispatch.run enabled noList (body strict p) realm arg q (.object target) with
  | some (.normal (.primitive .undef),_) => true
  | _ => false

def Performed (strict : Bool) (p : Probe) (arg : V) (q : FunctionDispatch.Request) :=
  ∃ vs h s, FunctionDispatch.collect noList realm q = some (.normal vs,h) ∧
    Successful strict p h arg vs s

theorem performed {strict p arg q} (ok : performs strict p arg q = true) :
    Performed strict p arg q := by
  unfold performs at ok
  split at ok
  · next s outcome =>
      obtain ⟨_,vs,h,_,_,step,done⟩ := FunctionDispatch.normal_iff.mp outcome
      exact ⟨vs,h,s,step,confirmed done⟩
  · cases ok

end JsProof.Test262.FunctionCallVectors
