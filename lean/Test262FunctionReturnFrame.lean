import Test262FunctionNewPrototype
import Test262LexicalInitAfter

/-!
Ordinary simple parameter lists, activation-local bindings and a read-only projection of the arguments object. Captures are used only when their bindings remain stable after creation. Strict and non-strict arguments aliasing are distinguished.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)

abbrev Env := List (String × V)

def fetch (x : String) : Env → Option V
  | [] => none
  | (name,v)::env => if x = name then some v else fetch x env

def slot : Nat → List A → Option A
  | _,[] => none
  | 0,a::_ => some a
  | i+1,_::as => slot i as

def initializeNames : List String → List V → Env
  | [],_ => []
  | x::xs,[] => (x,.undef)::initializeNames xs []
  | x::xs,v::vs => (x,v)::initializeNames xs vs

structure Frame where
  strict : Bool
  formal : List String
  actual : List V
  localNames : Env
  captured : Env := []

def enter (strict : Bool) (names : List String) (args : List V) (outer : Env := []) : Frame :=
  ⟨strict,names,args,initializeNames names args,outer⟩

def Frame.get (f : Frame) (x : String) := fetch x f.localNames <|> fetch x f.captured
def Frame.assign (f : Frame) (x : String) (v : V) : Frame :=
  {f with localNames := (x,v)::f.localNames}

/-- Projection of simple arguments on distinct formals. No observed call
deletes or redefines an argument property. A missing own index is read
as undefined under the clean ordinary prototype assumption. -/
def Frame.argument (f : Frame) (i : Nat) : V :=
  match slot i f.actual with
  | none => .undef
  | some original =>
    if f.strict then original
    else match slot i f.formal with
      | none => original
      | some x => (fetch x f.localNames).getD original

theorem local_first (f : Frame) (x : String) (v : V) :
    (f.assign x v).get x = some v := by
  unfold Frame.get Frame.assign
  simp only [fetch,ite_true]
  rfl

theorem untouched (f : Frame) (x y : String) (v : V) (diff : y ≠ x) :
    (f.assign x v).get y = f.get y := by
  unfold Frame.get Frame.assign
  simp only [fetch,ite_eq_right diff]

theorem captured {f : Frame} {x v} (missing : fetch x f.localNames = none)
    (found : fetch x f.captured = some v) : f.get x = some v := by
  unfold Frame.get
  rw [missing]
  exact found

theorem mapped {f : Frame} {i x v} (sloppy : f.strict = false)
    (index : slot i f.formal = some x) (provided : slot i f.actual = some v) (w) :
    (f.assign x w).argument i = w := by
  unfold Frame.argument Frame.assign
  simp only [sloppy,index,provided,fetch,ite_true]
  rfl

theorem unmapped {f : Frame} {i v} (provided : slot i f.actual = some v)
    (independent : f.strict = true ∨ slot i f.formal = none) (x w) :
    (f.assign x w).argument i = v := by
  unfold Frame.argument Frame.assign
  dsimp only
  rw [provided]
  rcases independent with strict|extra
  · rw [strict]; rfl
  · cases f.strict <;> simp only [extra] <;> rfl

theorem first (strict : Bool) (v : V) (rest : List V) (outer : Env) :
    (enter strict [] (v::rest) outer).argument 0 = v := by
  cases strict <;> rfl

theorem extra (strict : Bool) (a b c d : V) (outer : Env) :
    let f := enter strict ["arg1","arg2"] [a,b,c,d] outer
    f.get "arg1" = some a ∧ f.get "arg2" = some b ∧ f.argument 2 = c ∧
    f.argument 3 = d ∧ f.argument 4 = .undef := by
  cases strict <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem supplied (strict : Bool) (v : V) (outer : Env) :
    (enter strict ["arg"] [] outer).get "arg" = some .undef ∧
    (enter strict ["arg"] [v] outer).get "arg" = some v := ⟨rfl,rfl⟩

inductive Code
  | constant (v : V)
  | identity
  | closed (binding : String)
  | step
  | append (suffix : Text)

def Code.names : Code → List String
  | .step | .append _ => ["arg"]
  | _ => []

structure Closure where
  code : Code
  strict : Bool
  captured : Env := []

/-- The closed code vocabulary has no control transfer other than a
single explicit return. Binding updates happen before transferring the
new parameter value back to the caller. -/
def Closure.run (c : Closure) (args : List V) : Option (V × Frame) := do
  let f := enter c.strict c.code.names args c.captured
  match c.code with
  | .constant v => pure (v,f)
  | .identity => pure (f.argument 0,f)
  | .closed name => pure (← f.get name,f)
  | .step =>
    let w ← LexicalInit.plusOne (← f.get "arg")
    pure (w,f.assign "arg" w)
  | .append suffix =>
    let .primitive (.text x) ← f.get "arg" | none
    let w := Objects.Value.primitive (.text (x ++ suffix))
    pure (w,f.assign "arg" w)

theorem inc (strict : Bool) (outer : Env) :
    let c : Closure := ⟨.step,strict,outer⟩
    let f := enter strict ["arg"] [num 1] outer
    c.run [num 1] = some (num 2,f.assign "arg" (num 2)) :=
  by
    dsimp only
    exact repack (show (enter strict ["arg"] [num 1] outer).get "arg" = some (num 1) from rfl)
      (repack LexicalInit.one_plus rfl)

theorem append (strict outer) (x y : Text) :
    let c : Closure := ⟨.append y,strict,outer⟩
    let v := Objects.Value.primitive (.text x)
    let w := Objects.Value.primitive (.text (x ++ y))
    let f := enter strict ["arg"] [v] outer
    c.run [v] = some (w,f.assign "arg" w) := rfl

theorem read_argument (strict outer v vs) :
    let c : Closure := ⟨.identity,strict,outer⟩
    c.run (v::vs) = some (v,enter strict [] (v::vs) outer) := by
  cases strict <;> rfl

end JsProof.Test262.FunctionReturn
