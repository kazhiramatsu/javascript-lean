import Test262TargetSuperClass

/-!
Global object references, Script lexical declarations and private class environments. The uncalled async function reaches Function.prototype through the extra AsyncFunction.prototype link.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitName
open JsProof.Objects
open GeneratorMeta (V fn key num)
open FunctionNew (Store deny)
open TopLevel (varProperty)
open TargetSuper (origin fresh lexically)
open CallTarget (read global root)

def k := key "await"
def c := key "C"
def begin := (FunctionNew.start.allocate root).2
def write (key : Key) (h : Store) (v : V) :=
  h.setNode global (root.put key (varProperty v))

def Variable (strict : Bool) (n : Nat) :=
  GlobalVar.Introduced global strict begin k (write k begin .undef) ∧
  GlobalVar.Placed global deny strict (write k begin .undef) k (num n) (write k begin (num n)) ∧
  read (write k begin (num n)) k (num n)

theorem initialized (strict : Bool) (n : Nat) : Variable strict n :=
  ⟨GlobalVar.introduced rfl _,GlobalVar.placed _ rfl _,get_iff.mpr rfl⟩

def asyncParent : Object := {prototype := some 1}
def allocated := ((begin.allocate asyncParent).2.allocate (fn 5 "await" 0)).2
def world : GeneratorMeta.World :=
  { helpers := .plain, heap := write k allocated (.object 6),
    slots := [(6,.method),(5,.plain),(4,.plain)] }

def AsyncBound :=
  begin.node 5 = none ∧ (begin.allocate asyncParent).2.node 6 = none ∧
  GlobalVar.FunctionBound global deny allocated k 6 world.heap ∧
  read world.heap k (.object 6) ∧
  world.heap.node 6 = some (fn 5 "await" 0) ∧
  world.heap.node 5 = some asyncParent ∧
  (fn 5 "await" 0).own (key "prototype") = none ∧
  Get deny world.heap 3 (key "prototype") (.object 3) 1 (.normal (.object 1),world.heap) ∧
  GeneratorMeta.ancestor world.heap 1 6 2 = some true ∧
  world.instanceTest (.object 6) 3 = some true

theorem asynchronous : AsyncBound :=
  ⟨rfl,rfl,GlobalVar.functionBound _ rfl,get_iff.mpr rfl,rfl,rfl,rfl,get_iff.mpr rfl,rfl,rfl⟩

def inner (o : Object) : TopLevel.Env := ⟨o,[]⟩

def Captured (o : Object) :=
  ∃ gap final,
    (inner o).declare (.script true) k .constant = some gap ∧
    gap.read (.script true) k = none ∧
    gap.initialize k (.object 6) = some final ∧
    final.read (.script true) k = some (.object 6) ∧
    final.assign (.script true) k .undef = none ∧ final.target = o

theorem captured (o : Object) : Captured o := ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Shape (h : Store) :=
  h.node 5 = some (TargetSuper.proto (some 0) 6) ∧
  h.node 6 = some (TargetSuper.constructor "await" 0 1 5) ∧
  Get deny h 6 (key "prototype") (.object 6) 1 (.normal (.object 5),h) ∧
  Get deny h 6 (key "name") (.object 6) 1 (.normal (GeneratorMeta.str "await"),h) ∧
  Get deny h 5 (key "constructor") (.object 5) 1 (.normal (.object 6),h)

def named := fresh origin "await" 0 begin

def Declaration (strict : Bool) :=
  Captured root ∧ Shape named ∧ named.node 4 = some root ∧ root.own k = none ∧
  ∃ gap final,
    (inner root).declare (.script strict) k .mutable = some gap ∧
    gap.read (.script strict) k = none ∧
    gap.initialize k (.object 6) = some final ∧
    lexically strict root [("await",6)] = some final ∧
    final.read (.script strict) k = some (.object 6) ∧
    (final.assign (.script strict) k .undef).isSome = true

theorem declared (strict : Bool) : Declaration strict :=
  ⟨captured _,⟨rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩,
    rfl,rfl,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

def startExpr := write c begin .undef
def builtExpr := fresh origin "await" 0 startExpr
def globalExpr := root.put c (varProperty (.object 6))
def finalExpr := builtExpr.setNode global globalExpr

def Expression (strict : Bool) :=
  GlobalVar.Introduced global strict begin c startExpr ∧
  Captured (root.put c (varProperty .undef)) ∧
  GlobalVar.Placed global deny strict builtExpr c (.object 6) finalExpr ∧
  read finalExpr c (.object 6) ∧ Shape finalExpr ∧
  finalExpr.node global = some globalExpr ∧
  (inner globalExpr).read (.script strict) k = none ∧ globalExpr.own k = none

theorem expression (strict : Bool) : Expression strict :=
  ⟨GlobalVar.introduced rfl _,captured _,GlobalVar.placed _ rfl _,get_iff.mpr rfl,
    ⟨rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩,rfl,rfl,rfl⟩

end JsProof.Test262.AwaitName
