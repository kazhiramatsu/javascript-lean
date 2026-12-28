import Test262CallWithReturn

/-!
Every observation is quantified over all function property-key spellings containing an opening parameter-list parenthesis. The other forms ignore the spelling argument. The result of an unsupported operation can never equal a successful observation list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallWith
open Objects (Heap Object ObjectId Descriptor)
open GeneratorMeta (V flag key ascii num str fn unpack repack)
open WithCapture (Memory Store Record Chain Action data variableSlot ctx write load normal
  assign returning constant capture under close)
open WithEval (globalScope environment)
open BlockAbrupt (follow)
open FunctionResolution (string)
open Values (Text)

structure Mutation where
  outer : Text
  n : Nat
  old : Text
  current : Text
  next : Text
  expectedGlobal : Text
  expectedOuter : Text
  expectedLocal : Text
  expectedResult : Text
  deriving Lean.ToExpr

structure Twice where
  x : Nat
  b : Text
  y : Nat
  z : Nat
  w : Text
  a : Nat
  c : Text
  global : Text
  first : Nat
  second : Text
  last : Text
  deriving Lean.ToExpr

inductive Program
  | transfer (retn : Bool) (m : Mutation)
  | callee (named : Bool) (x : Nat) (y : Text) (z expectedGlobal : Nat)
      (expectedField : Text) (expectedCallee : Nat)
  | placement (inside : Bool) (x y expected : Nat)
  | caught (inner : Bool) (x y : Nat) (z : Option Nat) (thrown expected : Nat)
  | replace (x y z expected : Nat)
  | membership (x y : Nat)
  | twice (p : Twice)
  deriving Lean.ToExpr

def singleton (r : Option V) := r.map fun v => [v]

def execute (before after : Text) : Program → Option (List V)
  | .transfer retn m => Exit.run retn (string m.outer) (num m.n) (string m.old)
      (string m.current) (string m.next)
  | .callee named x y z .. => Callee.run named (num x) (string y) (num z)
  | .placement inside x y _ => singleton (Captured.first (num x) (num y) inside)
  | .caught inner x y z tag _ => singleton
      (Captured.run (num x) (num y) (num tag) (z.map num) inner)
  | .replace x y z _ => singleton (Captured.replace (num x) (num y) (num z))
  | .membership x y => FunctionKey.run (num x) (num y) before after
  | .twice p => Captured.twice (num p.x) (string p.b) (num p.y) (num p.z) (string p.w)
      (num p.a) (string p.c)

def Program.actual : Program → List V
  | .transfer retn m =>
    [string m.outer,string m.current,string m.next,flag false,string (if retn then m.next else m.outer)]
  | .callee _ x y z .. => [num x,string y,num z,flag true]
  | .placement inside x y _ => [num (if inside then y else x)]
  | .caught _ _ y z .. => [num (z.getD y)]
  | .replace _ y .. => [num y]
  | .membership .. => [flag false,flag true,flag false,flag false]
  | .twice p => [str "undefined",num p.y,string p.w,string p.w]

def Program.required : Program → List V
  | .transfer _ m =>
    [string m.expectedGlobal,string m.expectedOuter,string m.expectedLocal,flag false,string m.expectedResult]
  | .callee _ _ _ _ x y z => [num x,string y,num z,flag true]
  | .placement _ _ _ n | .caught _ _ _ _ _ n | .replace _ _ _ n => [num n]
  | .membership .. => [flag false,flag true,flag false,flag false]
  | .twice p => [string p.global,num p.first,string p.second,string p.last]

theorem runs (before after : Text) (p : Program) :
    execute before after p = some p.actual := by
  cases p with
  | transfer retn m => rw [execute,Exit.observed]; cases retn <;> rfl
  | callee => exact Callee.observations ..
  | placement inside x y _ =>
    cases inside
    · rw [execute,(Captured.placement _ _).1]; rfl
    · rw [execute,(Captured.placement _ _).2]; rfl
  | caught _ _ _ z _ _ => rw [execute,Captured.after]; cases z <;> rfl
  | replace => rw [execute,Captured.retain]; rfl
  | membership => exact FunctionKey.universal ..
  | twice => exact Captured.third_ignored ..

def Observed (p : Program) := ∀ before after, execute before after p = some p.required

def check (p : Program) := decide (p.actual = p.required)

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok before after
    rw [runs,of_decide_eq_true ok]
  · intro every
    exact decide_eq_true (Option.some.inj ((runs [] [] p).symm.trans (every [] [])))

end JsProof.Test262.CallWith
