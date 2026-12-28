import Test262FunctionResolutionDormant

/-!
Readings include guard outcomes and values that remain after calls complete. For inert declarations the profile checks only callable identity, without interpreting the uncalled bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionResolution
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter setup declare invoke bodyAt World Closure)
open VariableGlobal (value global store erase world)
open VariableHoist (populate allocate reserve)

open FunctionNew (Form)
abbrev Mode := FunctionReturn.Mode

inductive Program
  | localNull (form : Form)
  | implicit (expected localValue : Nat)
  | confined
  | throwText (value expected : Text)
  | signal
  | fallthrough (form : Form)
  | bare (form : Form) (expected : Nat)
  | privateExpr (n : Nat) (first second : Text)
  | method (s kind expected : Text)
  | deletion (inside : Bool) (s : Text)
  | expressions (named : Bool) (first second a b : Text)
  | overwrite (inside : Bool) (n : Nat) (kind : Text) (expected : Nat)
  | duplicate (n : Nat) (s : Text)
  | last (a b x y : Text)
  | dormant (s : Text)
  | nested (a b : Text)
  | escaped (before : List Text) (v expected : Text)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .implicit .. | .deletion .. => .sloppy
  | _ => .both

def sequence (xs : List Text) := xs.map fun s => ("__func",string s)

def execute (strict : Bool) : Program → Option (List V)
  | .localNull _ => do pure [← Effects.nullResult strict]
  | .implicit .. => Effects.uncaptured strict false
  | .confined => Effects.uncaptured strict true
  | .throwText x _ => Effects.catchValue strict (string x)
  | .signal => Effects.catchValue strict (flag true)
  | .fallthrough _ => Effects.complete strict false
  | .bare .. => Effects.complete strict true
  | .privateExpr n .. => Expression.privateResult strict n
  | .method s .. => Method.run strict (string s)
  | .deletion inside s => Binding.run strict inside (string s)
  | .expressions named a b .. => Expression.run strict named (string a) (string b)
  | .overwrite inside n .. =>
    if inside then Override.localRun strict (num n) else Override.globalRun strict (num n)
  | .duplicate n s => do
    let [same,a,b] ← Repeated.run strict (num n) (string s) | none
    pure [same,flag (decide (a = b))]
  | .last a b .. => Repeated.twoCalls strict (string a) (string b)
  | .dormant s => Dormant.run s
  | .nested .. => Dormant.nested
  | .escaped before x _ => do
    pure [← Repeated.oldCall strict (sequence before ++ [("__func",string x)])]

def Program.actual : Program → List V
  | .localNull _ => [.primitive .null]
  | .implicit .. => [flag true,num 1,num 1]
  | .confined => [flag true,flag true,flag true]
  | .throwText v _ => [string v,.undef]
  | .signal => [flag true,.undef]
  | .fallthrough _ => [.undef,flag true]
  | .bare .. => [.undef,num 1]
  | .privateExpr .. | .nested .. => [str "function",str "undefined"]
  | .method s .. => [str "function",string s]
  | .deletion _ s => [flag false,string s]
  | .expressions _ a b .. => [flag true,string a,string b]
  | .overwrite _ n .. => [str "function",num n]
  | .duplicate .. => [flag true,flag true]
  | .last _ b .. => [string b,string b]
  | .dormant _ => List.replicate 6 (str "function")
  | .escaped _ v _ => [string v]

def Program.required : Program → List V
  | .implicit a b => [flag true,num a,num b]
  | .throwText _ expected => [string expected,.undef]
  | .bare _ expected => [.undef,num expected]
  | .privateExpr _ a b | .nested a b => [string a,string b]
  | .method _ kind expected => [string kind,string expected]
  | .expressions _ _ _ a b => [flag true,string a,string b]
  | .overwrite _ _ kind n => [string kind,num n]
  | .last _ _ a b => [string a,string b]
  | .escaped _ _ s => [string s]
  | .localNull _ => [.primitive .null]
  | .signal => [flag true,.undef]
  | .confined => [flag true,flag true,flag true]
  | .fallthrough _ => [.undef,flag true]
  | .deletion _ s => [flag false,string s]
  | .duplicate .. => [flag true,flag true]
  | .dormant _ => List.replicate 6 (str "function")

def check (p : Program) := decide (p.actual = p.required)

theorem normalized {p} : check p = true ↔ p.actual = p.required :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem runs (strict p) (mode : (Program.mode p).includes strict = true) :
    execute strict p = some p.actual := by
  cases p with
  | implicit _ _ => cases strict <;> first | rfl | cases mode
  | deletion inside s =>
    cases strict with
    | true => cases mode
    | false => exact (Binding.declaration inside (string s)).2.2.1
  | expressions named _ _ _ _ => cases named <;> rfl
  | overwrite inside _ _ _ => cases inside <;> rfl
  | duplicate n s =>
    refine repack (Repeated.twice strict (num n) (string s)) ?_
    change some [flag true,flag (decide (string s = string s))] = _
    rw [decide_eq_true rfl]
    rfl
  | escaped before x _ => exact repack (Repeated.earlier strict (sequence before) (string x)) rfl
  | _ => cases strict <;> rfl

theorem check_iff {p strict} (mode : (Program.mode p).includes strict = true) :
    check p = true ↔ execute strict p = some p.required := by
  rw [runs strict p mode,Option.some.injEq]
  exact normalized

end JsProof.Test262.FunctionResolution
