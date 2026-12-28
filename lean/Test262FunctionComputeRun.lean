import Test262FunctionComputeParameters

/-!
Each observed operand is paired with the assertion's expected value under ECMAScript strict equality. Computation failures never witness a successful comparison. The callable classification is used only on a fresh function from ordinary allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Number Text)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open Compound.ArithmeticNumber (sum product)

inductive Program
  | identity (x expected : Nat) (kind : Text)
  | coerce (x : Nat) (s expected kind : Text)
  | join (a sep b expected kind : Text)
  | factorial (form : Recursive.Form) (depth expected : Nat)
  | literal (s kind expected : Text)
  | increment (x expected : Nat) (kind : Text)
  | nested (a b c expected : Nat) (kind : Text)
  | fields (viaArgs viaFormal : Fields.Input)
  | callback (x m expected : Nat)
  deriving Lean.ToExpr

def tag (name : String) (arity : Nat) : Option V := do
  let h := FunctionNew.prepared name arity
  let f ← h.node 5
  let .data (.primitive (.text _)) .. ← f.own (key "name") | none
  pure (str "function")

def measured (arity : Nat) (call : Option V) : Option (List V) := do
  let k ← tag "__func" arity
  pure [k,← call]

def invokeBoth (strict : Bool) (a b : Fields.Input) : Option (List V) := do
  let first ← tag "__func" 0
  let v ← Fields.run strict false a
  let second ← tag "func__" 1
  pure [first,v,second,← Fields.run strict true b]

def single (result : Option V) := result.map fun v => [v]

def execute (strict : Bool) : Program → Option (List V)
  | .identity x .. => Inline.run strict (.identity x)
  | .coerce x s .. => Inline.run strict (.coerce x s)
  | .join a sep b .. => Inline.run strict (.join a sep b)
  | .factorial form depth _ => Recursive.eval strict form depth
  | .literal s .. => measured 0 (FunctionResolution.Last.call
      (FunctionResolution.installed strict "__func" (string s)) "__func")
  | .increment x .. => measured 1 (Parameters.readBack "arg" (Parameters.prefixCall strict (num x)))
  | .nested a b c .. => measured 3 (Parameters.readBack "arg1"
      (Parameters.nested strict (num a) (num b) (num c)))
  | .fields first second => invokeBoth strict first second
  | .callback x m _ => single (Parameters.multiply strict (.object 5) (num x) (num m))

def Program.actual : Program → Option (List V)
  | .identity x .. => (Inline.value (.identity x)).bind Inline.publish
  | .coerce x s .. => (Inline.value (.coerce x s)).bind Inline.publish
  | .join a sep b .. => (Inline.value (.join a sep b)).bind Inline.publish
  | .factorial form depth _ => Recursive.outcome form depth
  | .literal s .. => some [str "function",string s]
  | .increment x .. => measured 1 (LexicalInit.plusOne (num x))
  | .nested a b c .. => measured 3 (Parameters.plus (num a) (num b) (num c))
  | .fields a b => some [str "function",Fields.result a,str "function",Fields.result b]
  | .callback x m _ => single (Parameters.value (num x) (num m))

def Program.required : Program → List V
  | .identity _ n k => [num n,string k]
  | .coerce _ _ s k | .join _ _ _ s k => [string s,string k]
  | .factorial form _ n => Recursive.readings form (num n)
  | .literal _ k s => [string k,string s]
  | .increment _ n k | .nested _ _ _ n k => [string k,num n]
  | .fields a b => [string a.kind,string a.expected,string b.kind,string b.expected]
  | .callback _ _ n => [num n]

theorem runs (strict p) : execute strict p = p.actual := by
  cases p with
  | identity | coerce | join => exact Inline.reports ..
  | factorial => exact Recursive.result ..
  | literal => rfl
  | increment x _ _ => rw [execute,Parameters.increment]; rfl
  | nested => rw [execute,Parameters.nested_value]; rfl
  | fields a b =>
    unfold execute invokeBoth
    exact repack (show tag "__func" 0 = some (str "function") from rfl)
      (repack (Fields.same strict false a)
        (repack (show tag "func__" 1 = some (str "function") from rfl)
          (repack (Fields.same strict true b) rfl)))
  | callback => rw [execute,Parameters.selected]; rfl

inductive Agrees : List V → List V → Prop
  | nil : Agrees [] []
  | value : ObjectBox.strict x y = true → Agrees xs ys → Agrees (x::xs) (y::ys)

def compareValues : List V → List V → Bool
  | [],[] => true
  | x::xs,y::ys => ObjectBox.strict x y && compareValues xs ys
  | _,_ => false

theorem compare_iff {xs ys} : compareValues xs ys = true ↔ Agrees xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      rw [compareValues,Bool.and_eq_true,ih]
      exact ⟨fun h => .value h.1 h.2,fun h => by cases h with | value a b => exact ⟨a,b⟩⟩

def check (p : Program) : Bool :=
  match p.actual with
  | some xs => compareValues xs p.required
  | none => false

def Observed (strict : Bool) (p : Program) :=
  ∃ xs, execute strict p = some xs ∧ Agrees xs p.required

theorem check_iff {p strict} : check p = true ↔ Observed strict p := by
  unfold check
  cases h : p.actual with
  | none =>
    constructor
    · intro no; cases no
    · rintro ⟨xs,run,_⟩; rw [runs,h] at run; cases run
  | some xs =>
    constructor
    · exact fun ok => ⟨xs,(runs _ _).trans h,compare_iff.mp ok⟩
    · rintro ⟨ys,run,agree⟩
      rw [runs,h] at run
      cases run
      exact compare_iff.mpr agree

end JsProof.Test262.FunctionCompute
