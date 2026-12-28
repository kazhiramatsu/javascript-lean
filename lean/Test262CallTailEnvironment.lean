import Test262TemplateTail
import Test262CallBaseReference
import Test262EvalCellsLookup

/-!
The modeled slots are f, eval, scope and callCount. Projected local cells supply reads. Named-expression self bindings are never assigned. Objects 2 and 3 denote distinct ordinary f and intrinsic eval identities. Only a sloppy, direct, intrinsic eval creates a deletable local alias. With resolution closes over the object record before the eval property is installed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTail
open Values (Number Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects (Object Descriptor ObjectId)
open Objects.Compound
open EvalCells (Memory Heap)
open WithEval (environment globalScope)
open JsProof.Test262.Runtime (Tokens)
open TemplateTail (Stack Label Within perform minusOne test_zero predecessor limit)

inductive Program where
  | factory | self | dynamic | localAlias | globalAlias | viaWith
  deriving Lean.ToExpr, DecidableEq

def Program.strictScript : Program → Bool
  | .factory | .self => true
  | _ => false

def Program.alias : Program → Bool
  | .factory | .self => false
  | _ => true

def Program.locals : Program → Bool
  | .factory | .self | .dynamic | .localAlias => true
  | _ => false

def Program.receiver : Program → V
  | .viaWith => .object 1
  | _ => .undef

def Program.chain : Program → List Env.Record
  | .viaWith => [environment,globalScope]
  | .globalAlias => [globalScope]
  | _ => [.frame 0,globalScope]

def Program.owner : Program → Env.Record
  | .viaWith => environment
  | .globalAlias => globalScope
  | _ => .frame 0

def Program.name (p : Program) := if p.alias then "eval" else "f"

def Program.lexical (p : Program) := if p.locals then Env.Record.frame 0 else globalScope

def Program.lexicals (p : Program) := if p.locals then [Env.Record.frame 0,globalScope] else [globalScope]

def fn : V := .object 2
def intrinsic : V := .object 3

def initial (p : Program) : Heap :=
  let g : Object := {prototype := some 4, properties := [
      (key "callCount",.data (num 0) true true false),
      (key "eval",.data intrinsic true false true)]}
  let world := if p.locals then g else
    g.put (key "f") (.data (if p = .viaWith then .undef else fn) true true false)
  let root := if p = .viaWith then world.put (key "scope") (.data (.object 1) true true false) else world
  let localNames : Memory := if p.locals then [(⟨0,"f"⟩,⟨fn,false⟩)] else []
  let cells := if p = .localAlias then EvalCells.put ⟨0,"eval"⟩ ⟨.undef,false⟩ localNames else localNames
  ⟨[root,{prototype := some 4},GeneratorMeta.fn 5 "f" 1,GeneratorMeta.fn 5 "eval" 1,
    {},{prototype := some 4}],cells⟩

def capture (p : Program) : Heap :=
  match p with
  | .viaWith =>
    let h := initial p
    let g := h.nodes.headD {}
    ⟨g.put (key "f") (.data fn true true false)::h.nodes.tail,[]⟩
  | _ => initial p

def publish (p : Program) : Heap :=
  let h := capture p
  match p with
  | .dynamic => {h with extra := EvalCells.install ⟨0,"eval"⟩ (some fn) h.extra}
  | .localAlias => {h with extra := EvalCells.put ⟨0,"eval"⟩ ⟨fn,false⟩ h.extra}
  | .globalAlias =>
    let g := h.nodes.headD {}
    ⟨g.put (key "eval") (.data fn true false true)::h.nodes.tail,[]⟩
  | .viaWith =>
    let scope : Object := {prototype := some 4,properties := [(key "eval",.data fn true true true)]}
    ⟨h.nodes.headD {}::scope::h.nodes.drop 2,[]⟩
  | _ => h

def ctx (name : String) := EvalCells.context name true

theorem throughWith :
    WithEval.assign (EvalCells.context "f") [environment,globalScope] globalScope
      (fun h => some (fn,h)) (initial .viaWith) = some (fn,capture .viaWith) ∧
    WithEval.fetch (EvalCells.context "scope") [globalScope] globalScope (capture .viaWith) =
      some (.object 1,capture .viaWith) ∧
    Env.putBinding (EvalCells.context "eval") (capture .viaWith) 1 fn =
      some (.normal (),publish .viaWith) := ⟨rfl,rfl,rfl⟩

theorem globalWrite :
    WithEval.assign (EvalCells.context "eval") [globalScope] globalScope
      (fun h => some (fn,h)) (capture .globalAlias) = some (fn,publish .globalAlias) := rfl

theorem localWrites :
    WithEval.fetch (EvalCells.context "eval") [.frame 0,globalScope] globalScope
      (capture .dynamic) = some (intrinsic,capture .dynamic) ∧
    EvalCells.fetch ⟨0,"eval"⟩ (capture .dynamic).extra = none ∧
    EvalCells.fetch ⟨0,"eval"⟩ (publish .dynamic).extra = some ⟨fn,true⟩ ∧
    EvalCells.fetch ⟨0,"eval"⟩ (publish .localAlias).extra = some ⟨fn,false⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

def instantiate : Heap :=
  let h := capture .dynamic
  {h with extra := EvalCells.install ⟨0,"eval"⟩ none h.extra}

theorem initialized :
    EvalCells.fetch ⟨0,"eval"⟩ instantiate.extra = some ⟨.undef,true⟩ ∧
    EvalCells.fetch ⟨0,"eval"⟩ (capture .localAlias).extra = some ⟨.undef,false⟩ ∧
    WithEval.fetch (EvalCells.context "f") [.frame 1,.frame 0,globalScope] (.frame 0) instantiate =
      some (fn,instantiate) ∧
    WithEval.assign (EvalCells.context "eval") [.frame 1,.frame 0,globalScope] (.frame 0)
      (fun h => some (fn,h)) instantiate = some (fn,publish .dynamic) ∧
    WithEval.assign (EvalCells.context "eval") [.frame 0,globalScope] (.frame 0)
      (fun h => some (fn,h)) (capture .localAlias) = some (fn,publish .localAlias) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem getFunction (p : Program) :
    WithEval.fetch (ctx "f") p.lexicals p.lexical (capture p) =
      some (fn,capture p) ∧
    WithEval.fetch (ctx "f") p.lexicals p.lexical (publish p) =
      some (fn,publish p) ∧ CallBase.withBase p.lexical = .undef := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem lookup (p : Program) :
    WithEval.fetch (ctx p.name) p.chain p.owner (publish p) = some (fn,publish p) ∧
    CallBase.withBase p.owner = p.receiver ∧
    (publish p).node 2 = some (GeneratorMeta.fn 5 "f" 1) := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem direct (p : Program) :
    CallBase.target (ctx p.name) p.chain (publish p) =
      some (.normal ⟨fn,p.receiver⟩,publish p) := by
  rw [← (lookup p).2.1]
  exact CallBase.located (lookup p).1

theorem different : fn ≠ intrinsic := by decide

end JsProof.Test262.CallTail
