import Test262BlockRedeclareNames

/-!
Actual ordinary function/prototype pairs and nondeletable Script global bindings. The lexical switch function exists before its declaration. Annex B.3.2.2 only publishes that function in non-strict Scripts on web-compatible hosts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockRedeclare
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take)
open FunctionNew.Read (Reader)
open Objects (Object Descriptor)
open Objects.Properties (Applied)
open Completions (Scalar)
open Completions.Flow (Clause chooseCases)

abbrev ScriptState := AnnexEval.State
def start : ScriptState := EvalCells.realm
def proto := start.functions.heap.nodes.length
def idFn := proto+1
def fnValue : V := .object idFn
def data (v : V) : Descriptor := .data v true true false

def allocate (s : ScriptState) (name : String) : ScriptState :=
  let (i,h) := FunctionNew.ordinary s.functions.heap name 0
  let world := {s.functions with heap := h}
  {s with functions := world.mark i .ordinary}

def createFn (name : String) : Option ScriptState := do
  let t := allocate start name
  let g ← Objects.Properties.define t.globals (key name) (.full (data fnValue))
  EvalGlobal.write {t with globals := g} name fnValue

structure Defined (x : String) (s : ScriptState) : Prop where
  created : ∃ g, Applied start.globals (key x) (.full (data fnValue)) g ∧
    EvalGlobal.Written {(allocate start x) with globals := g} x fnValue s

theorem created_iff {x s} : createFn x = some s ↔ Defined x s := by
  constructor
  · intro h
    obtain ⟨g,installed,h⟩ := unpack h
    exact ⟨g,Objects.Properties.define_iff.mp installed,EvalGlobal.write_iff.mp h⟩
  · rintro ⟨g,installed,wrote⟩
    exact repack (Objects.Properties.define_iff.mpr installed) (EvalGlobal.write_iff.mpr wrote)

def Pair (x : String) (s : ScriptState) :=
  s.functions.heap.node idFn = some (FunctionNew.ordinaryFunction x 0 proto) ∧
  s.functions.heap.node proto = some (FunctionNew.ordinaryPrototype idFn) ∧
  s.functions.role idFn = .ordinary

theorem fresh_pair (x : String) :
    start.functions.heap.node idFn = none ∧ start.functions.heap.node proto = none ∧
      Pair x (allocate start x) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Defined.pair {x s} (ok : Defined x s) : Pair x s := by
  obtain ⟨g,_,w⟩ := ok.created
  rw [w.frame]
  exact (fresh_pair x).2.2

def variableState (x : String) := EvalGlobal.declare start x false

def marker (strict : Bool) :=
  (JumpBlock.instantiate .script (JumpBlock.extra strict true)).enter

def executeSwitch (strict fallback : Bool) : Option ScriptState := do
  let g ← if strict then pure start else variableState "g"
  let block := allocate g "g"
  guard (chooseCases (.bool true) [clause fallback] = [clause fallback])
  let reached ← (marker strict).evaluate
  match reached.leave.legacy with
  | .absent => pure block
  | .installed => EvalGlobal.write block "g" fnValue
  | _ => none

theorem declaration_reached (strict : Bool) :
    (marker strict).evaluate = some ⟨.script,if strict then .absent else .installed,
      some JumpBlock.innerId,true⟩ := by
  cases strict <;> rfl

theorem strict_switch (fallback : Bool) :
    executeSwitch true fallback = some (allocate start "g") ∧
    (allocate start "g").globals.own (key "g") = none :=
  ⟨by cases fallback <;> rfl,rfl⟩

def legacy := {start with globals := start.globals.put (key "g") (data .undef)}

theorem alias_ready : variableState "g" = some legacy := rfl

theorem web_switch {fallback s} : executeSwitch false fallback = some s ↔
    EvalGlobal.Written (allocate legacy "g") "g" fnValue s := by
  rw [← EvalGlobal.write_iff]
  cases fallback <;> rfl

def evaluate (strict : Bool) (p : Program) : Option ScriptState :=
  match p with
  | .branch fallback => executeSwitch strict fallback
  | _ =>
    match collapse p.global with
    | some .functionDecl => createFn p.name
    | some .variableDecl => variableState p.name
    | none => none

theorem order_invariant (strict : Bool) (left right : Nat) (s : ScriptState) :
    evaluate strict (.ordinary left right) = some s ↔ Defined "f" s := by
  unfold evaluate
  dsimp only [Program.global]
  rw [either_order]
  exact created_iff

theorem single_var (strict : Bool) (n : Nat) :
    evaluate strict (.blockVar n) = variableState "f" := by
  unfold evaluate
  dsimp only [Program.global]
  rw [duplicates]
  rfl

theorem dormant (strict : Bool) (n : Nat) (s : ScriptState) :
    evaluate strict (.dormant n) = some s ↔ Defined "x" s := created_iff

end JsProof.Test262.BlockRedeclare
