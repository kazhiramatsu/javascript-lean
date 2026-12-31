import Test262FunctionCallVectorsChecks

/-! OrdinaryHasInstance is evaluated with the invoked function's home intrinsics. The own internal wrapper slot determines which unmodified valueOf is used. Object.prototype.valueOf returns the original ordinary object. -/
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

def realm : Store := (FunctionThis.initial.allocate {prototype := some (FunctionThis.proto .here .object)}).2
def ordinary : V := .object FunctionThis.initial.nodes.length
def top : V := .object (FunctionThis.global .here)
def box := FunctionThis.box .here
def globalId := FunctionThis.global .here

theorem ordinary_fresh : FunctionThis.initial.node FunctionThis.initial.nodes.length = none := by rfl'
theorem ordinary_created : realm.node FunctionThis.initial.nodes.length =
    some {prototype := some (FunctionThis.proto .here .object)} := by rfl'

def unbox (h : Store) : V → Option V
  | .object i =>
    match h.extra.boxed.lookup i with
    | some (.flag b) => some (.primitive (.flag b))
    | some (.number n) => some (.primitive (.number n))
    | some (.text s) => some (.primitive (.text s))
    | none => some (.object i)
    | _ => none
  | _ => none

structure Probe where
  kind : Option Family
  expected : V
  args : ArgumentsTest
  deriving Repr, Lean.ToExpr

def observe (h : Store) (v : V) (p : Probe) : Option Bool := do
  match p.kind with
  | none => return same v p.expected
  | some kind =>
    let s ← FunctionThis.membership h v ⟨.here,kind⟩ true
    return same (← unbox s v) p.expected

def Observed (h : Store) (v : V) (p : Probe) : Prop :=
  match p.kind with
  | none => same v p.expected = true
  | some kind => ∃ s x, HasInstance.ResultOf FunctionThis.operators h (.object (ctor .here kind)) v
      (.normal true,s) ∧ unbox s v = some x ∧ same x p.expected = true

theorem observed {h v p} (ok : observe h v p = some true) : Observed h v p := by
  unfold observe at ok
  unfold Observed
  cases kind : p.kind with
  | none => rw [kind] at ok; exact Option.some.inj ok
  | some k =>
    rw [kind] at ok
    obtain ⟨s,member,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨x,got,eq⟩ := Assign.bind_some_iff.mp tail
    exact ⟨s,x,FunctionThis.checked_member member,got,Option.some.inj eq⟩

end JsProof.Test262.FunctionCallVectors
