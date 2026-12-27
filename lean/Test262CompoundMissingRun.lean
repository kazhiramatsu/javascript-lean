import Test262CompoundMissingRead

/-!
The worklist of matching declarations is empty for an unbound
identifier. A declared var has one mutable cell. The separate valid
predicate checks freshness against pinned global and harness names.
The assignment machine decides whether the RHS is evaluated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundMissing
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open CompoundEnv (context initial unsupported referenceError referenceMatch)
open Objects.Compound.Env (Record)

def ctx (strict : Bool) (x : String) : Objects.Compound.Env.Context State :=
  {context strict unsupported with name := GeneratorMeta.ascii x}

def unbound (strict : Bool) (x : String) (h : World) (_ : Option Text) :
    Option (Outcome State V) :=
  let c := ctx strict x
  Objects.Compound.chain (Objects.Compound.Env.resolve c h []) fun ref t =>
    Objects.Compound.chain (Objects.Compound.Env.read c t ref) fun pair u =>
      some (.normal pair.2,u)

def Fault.start : Fault → World
  | .lhs .. => initial
  | .rhs _ old .. => put initial "outer" old

def Fault.op : Fault → Operator
  | .lhs _ op _ | .rhs _ _ op _ => op

def Fault.actions (strict : Bool) : Fault → Objects.Compound.Actions State (Option Record) Record
  | .lhs x _ arg => Objects.Compound.Env.actions (ctx strict x) [] (CompoundEnv.rhs arg)
      CompoundEnv.applyOp
  | .rhs x _ _ absent => Objects.Compound.Env.actions (ctx strict x) [.frame 0]
      (unbound strict absent) CompoundEnv.applyOp

def Fault.run (strict : Bool) (f : Fault) :=
  Objects.Compound.run (f.actions strict) f.op f.start

def Fault.Demanded : Fault → Prop
  | .lhs .. => True
  | .rhs _ old op _ => op.skip old = false

def observe (h : World) (e : V) : Assertion → Bool
  | .instanceOf =>
    match e with
    | .object i => decide (ObjectBox.chain h (CompoundEnv.ctor+1) h.nodes.length i = some true)
    | _ => false
  | .constructor expected =>
    referenceMatch h e &&
      match expected with
      | none => true
      | some v => decide (CompoundEnv.load h 0 = some v)

def Test.check (strict : Bool) (test : Test) : Bool :=
  test.fault.valid &&
    match test.fault.run strict with
    | some (.throwValue e,t) => observe t e test.assertion
    | _ => false

def Program.check (strict : Bool) (p : Program) : Bool :=
  p.materialize.any (Test.check strict)

def Program.both (p : Program) := p.check false && p.check true
end JsProof.Test262.CompoundMissing
