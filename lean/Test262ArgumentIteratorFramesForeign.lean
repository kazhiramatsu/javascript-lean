import Test262ArgumentIteratorFramesCases

/-! The two template strings are closed, substitution-free ASCII scripts.
The indirect call uses a fresh global record, with its own Array
intrinsics. Object identifiers are local to that realm. Only a string
completion crosses back. The host pins the source before allowing eval. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

def template (unpack_ : Bool) : String :=
  "\nfunction f(" ++ (if unpack_ then "[a]" else "a") ++
  ", b, c) {\n  return arguments[Symbol.iterator].name;\n}\nf(" ++
  (if unpack_ then "[1]" else "1") ++ ", 2, 3);\n"

def payload (u : Bool) : Actuals := ⟨u,1,2,3⟩

structure Eval where
  source : Text
  expect : Text
  deriving Lean.ToExpr

def eval (u : Bool) (e : Eval) : Option Bool := do
  guard (decide (e.source = ascii (template u)))
  let m ← init (payload u)
  return title m e.expect

def Evaluated (u : Bool) (e : Eval) :=
  e.source = ascii (template u) ∧
  ∃ m, init (payload u) = some m ∧ Named m e.expect ∧ e.expect = ascii "values"

theorem evaluated {u e} (ok : eval u e = some true) : Evaluated u e := by
  unfold eval at ok
  obtain ⟨_,a,r⟩ := unpack ok
  obtain ⟨m,h,r⟩ := unpack r
  have t : title m e.expect = true := Option.some.inj r
  refine ⟨of_decide_eq_true (ScopeEval.allowed a),m,h,title_at t,?_⟩
  have read : methodName m = some (.primitive (.text e.expect)) := of_decide_eq_true t
  rw [prepared] at h
  cases h
  rw [(descriptor (payload u)).2.2.2.2] at read
  change some (.primitive (.text (ascii "values")) : V) = _ at read
  exact (Values.Datum.text.inj (Value.primitive.inj (Option.some.inj read))).symm

end JsProof.Test262.ArgumentIteratorFrames
