import Test262StatementPairEvalEngine

/-!
A projected realm with the array prototype, Object.getPrototypeOf, Array and eval. The return transition drops the eval lexical environment. Caller writes retain any configurable function binding published by direct sloppy eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPairEval
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)
open StatementPair (Frame Place Ran)
open ArrowBindings (property)
open EvalResult (Site Engine perform)

open GeneratorMeta (fn hidden link)

def heap : Store :=
  let (get,h) := ArrowBindings.initial.allocate (fn 1 "getPrototypeOf" 1)
  let obj := ((h.node 2).getD {}).put (key "getPrototypeOf") (.data (.object get) true false true)
  let (_,t) := (h.setNode 2 obj).allocate (fn 1 "Array" 1 [link ArrowBindings.arrayProto false])
  (t.allocate (fn 1 "eval" 1)).2

def root : Object := {properties := [hidden "Object" (.object 2) true,
  hidden "Array" (.object 6) true,hidden "eval" (.object 7) true,hidden "undefined" .undef false false]}

theorem references :
    property heap (.object 2) (key "getPrototypeOf") = some (.object 5) ∧
    property heap (.object 6) (key "prototype") = some (.object ArrowBindings.arrayProto) ∧
    heap.node 7 = some (fn 1 "eval" 1) := ⟨rfl,rfl,rfl⟩

/-- The caller declares both variables before entering the initializer.
The set of names is determined by the outer Script alone. -/
def reserve (strict : Bool) (extra : Option Nat) : Option Frame := do
  let e ← (Env.mk root []).declare (.script strict) (key "result") .variable
  let env ← match extra with
    | none => some e
    | some _ => e.declare (.script strict) (key "expected") .variable
  guard (VariableGlobal.value env.target (.name "eval") = some (.object 7))
  pure ⟨heap,env,none⟩

theorem reserved {strict extra s} (ok : reserve strict extra = some s) :
    s.heap = heap ∧ s.env.locals = [] ∧
    s.env.target.own (key "eval") = some (.data (.object 7) true false true) ∧
    s.env.target.own (key "result") = some (.data .undef true true false) ∧
    s.env.target.own (key "expected") = extra.map (fun _ => .data .undef true true false) ∧
    s.env.target.own (key "fn") = none := by
  cases extra <;> cases ok <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def write (g : Object) (name : String) (v : V) : Option Object := do
  guard (g.own (key name) = some (.data .undef true true false))
  VariableGlobal.write g (.name name) v

theorem written {g name v h} (ok : write g name v = some h) :
    h.own (key name) = some (.data v true true false) ∧
    ∀ k, k ≠ key name → h.own k = g.own k := by
  obtain ⟨_,a,b⟩ := unpack ok
  have desc := allowed a
  change LexicalDynamic.put g (key name) v = _ at b
  rw [LexicalDynamic.put,desc] at b
  cases b
  exact ⟨Object.own_put ..,fun _ diff => Object.own_put_other _ diff _⟩

def writeExpected (g : Object) : Option Nat → Option Object
  | none => some g
  | some n => write g "expected" (num n)

def commit (inner : Frame) (v : V) (extra : Option Nat) : Option Frame := do
  let g ← write inner.env.target "result" v
  let h ← writeExpected g extra
  pure {inner with env := ⟨h,[]⟩}

theorem committed {inner v extra final} (ok : commit inner v extra = some final) :
    final.env.locals = [] ∧ final.heap = inner.heap ∧ final.closure = inner.closure ∧
    final.env.target.own (key "result") = some (.data v true true false) ∧
    final.env.target.own (key "fn") = inner.env.target.own (key "fn") ∧
    match extra with
    | none => final.env.target.own (key "expected") = inner.env.target.own (key "expected")
    | some n => final.env.target.own (key "expected") = some (.data (num n) true true false) := by
  obtain ⟨g,first,r⟩ := unpack ok
  obtain ⟨h,second,out⟩ := unpack r
  cases out
  obtain ⟨hit,same⟩ := written first
  have kept := same (key "fn") (by decide)
  cases extra with
  | none =>
    cases second
    exact ⟨rfl,rfl,rfl,hit,kept,same (key "expected") (by decide)⟩
  | some n =>
    obtain ⟨h,k⟩ := written (show write g "expected" (num n) = _ from second)
    exact ⟨rfl,rfl,rfl,(k (key "result") (by decide)).trans hit,(k (key "fn") (by decide)).trans kept,h⟩

end JsProof.Test262.StatementPairEval
