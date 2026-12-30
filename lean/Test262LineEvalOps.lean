import Test262LineEvalLex
import Test262CompoundNumbers
import Test262EvalResultProbe
import Test262LexicalDynamicState
import NumberOrder

/-!
Parse the complete cooked argument and evaluate it as direct eval. Its only admitted declarations are fresh locals or the caller's already allocated x. Both paths resolve result through the same enclosing environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LineEval
open JsProof.Values (Text Number)
open JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number)
open TopLevel (Env varProperty)
open JsProof.Objects.Assign (bind_some_iff)

inductive Op where
  | add | sub | mul | div | rem | right | left | lt
  deriving Repr, Lean.ToExpr

def Op.tag : Op → Option Objects.Compound.Binary
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .rem => some .mod
  | .right => some .shr
  | .left => some .shl
  | .lt => none

def Op.apply (op : Op) (a b : Number) : Option Objects.Value :=
  match op.tag with
  | none => some (.primitive (.flag (a.lt b)))
  | some tag => do return .primitive (.number (← Compound.ArithmeticNumber.run a b tag))

def operator : Tokens → Option (Op × Tokens)
  | ⟨.plus,_,_⟩::t => some (.add,t)
  | ⟨.minus,_,_⟩::t => some (.sub,t)
  | ⟨.star,_,_⟩::t => some (.mul,t)
  | ⟨.word "op:/",_,_⟩::t => some (.div,t)
  | ⟨.word "op:%",_,_⟩::t => some (.rem,t)
  | ⟨.word "op:>>",_,_⟩::t => some (.right,t)
  | ⟨.word "op:<<",_,_⟩::t => some (.left,t)
  | ⟨.word "op:<",_,_⟩::t => some (.lt,t)
  | _ => none

def computation (ts : Tokens) : Option (Op × Tokens) := do
  let (op,t) ← operator (← take [.word "var",.word "x",.eq,.word "y"] ts)
  return (op,← take [.word "z",.semi] t)

inductive Body where
  | numeral (n : Nat)
  | publish (op : Op)
  deriving Repr, Lean.ToExpr

def body : Tokens → Option Body
  | [⟨.number n,_,_⟩] | [⟨.number n,_,_⟩,⟨.semi,_,_⟩] => some (.numeral n)
  | ts => do
    let (op,t) ← computation ts
    let [] ← take [.word "result",.eq,.word "x",.semi] t | none
    return .publish op

def decode (s : Text) : Option Body := (nested s).bind body

theorem decoded (ok : decode s = some b) :
    ∃ ts, s.all WhiteLex.bmp = true ∧ Scanned false (s.flatMap LiteralSpace.utf8) ts ∧
      body ts = some b := by
  obtain ⟨ts,step,parsed⟩ := bind_some_iff.mp ok
  exact ⟨ts,(inside step).1,(inside step).2,parsed⟩

/-- The four existing global slots are ordinary writable Script variables. -/
def global (x y z r : Objects.Value) : Env :=
  ⟨{ properties := [
    (key "y",varProperty y),(key "z",varProperty z),
    (key "x",varProperty x),(key "result",varProperty r)] },[]⟩

def empty : Env := ⟨{},[]⟩

def declarations (strict : Bool) : Option Env := do
  let mode := TopLevel.Goal.script strict
  let s ← empty.declare mode (key "y") .variable
  let s ← s.declare mode (key "z") .variable
  let s ← s.declare mode (key "x") .variable
  s.declare mode (key "result") .variable

theorem initialized (strict : Bool) :
    declarations strict = some (global .undef .undef .undef .undef) := rfl

/-- A variable declaration inside strict eval creates a fresh local cell.
Sloppy eval sees the caller's existing global variable. -/
def enter (strict : Bool) (s : Env) : Option Env := do
  if strict then return s.push (key "x") TopLevel.Kind.variable.initial
  return {s with target := ← LexicalDynamic.declare s.target (key "x") true}

def run (direct strict : Bool) (b : Body) (s : Env) :
    Option (EvalResult.Completion × Env) := do
  guard direct
  match b with
  | .numeral n => return (.normal (number n),s)
  | .publish op =>
    let g := TopLevel.Goal.script strict
    let t ← enter strict s
    let .primitive (.number y) ← t.read g (key "y") | none
    let .primitive (.number z) ← t.read g (key "z") | none
    let v ← op.apply y z
    let t ← t.assign g (key "x") v
    let x ← t.read g (key "x")
    let t ← t.assign g (key "result") x
    return (.normal x,⟨t.target,s.locals⟩)

def engine : EvalResult.Engine Body Env :=
  ⟨fun s => (decode s).map (.body false),run⟩

def retained (strict : Bool) (old now : Objects.Value) :=
  if strict then old else now

theorem scope (strict : Bool) (x y z r : Objects.Value) :
    ∃ t, enter strict (global x y z r) = some t ∧
      t.read (.script strict) (key "x") = some (if strict then .undef else x) ∧
      t.read (.script strict) (key "y") = some y ∧
      t.read (.script strict) (key "z") = some z ∧
      t.read (.script strict) (key "result") = some r := by
  cases strict <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem publish {op : Op} {y z : Number} {v : Objects.Value}
    (ok : op.apply y z = some v) (strict : Bool) (x r : Objects.Value) :
    run true strict (.publish op)
      (global x (.primitive (.number y)) (.primitive (.number z)) r) =
      some (.normal v,global (retained strict x v)
        (.primitive (.number y)) (.primitive (.number z)) v) := by
  cases strict
  · change (op.apply y z).bind (fun w => some (EvalResult.Completion.normal w,
      global w (.primitive (.number y)) (.primitive (.number z)) w)) = _
    rw [ok];rfl
  · change (op.apply y z).bind (fun w => some (EvalResult.Completion.normal w,
      global x (.primitive (.number y)) (.primitive (.number z)) w)) = _
    rw [ok];rfl

theorem performed {b : Body} {s t : Env} {v : Objects.Value} {source : Text}
    (strict : Bool) (parsed : decode source = some b)
    (completed : run true strict b s = some (.normal v,t)) :
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text source)) s (.normal v) t := by
  have typed : engine.parse source = some (.body false b) := by
    change (decode source).map _ = _
    rw [parsed];rfl
  have same : (EvalResult.Site.mk strict true).strict false = strict := by
    cases strict <;> rfl
  exact EvalResult.Performs.complete (e := engine) (site := ⟨strict,true⟩)
    (arg := .primitive (.text source)) (c := .normal v) (s := s) (t := t) (strings := true)
    rfl rfl typed (by rw [same];exact completed)

end JsProof.Test262.LineEval
