import Test262IteratorStreamRealm

/-!
Bind callback formals in order. A missing argument binds undefined and
a formal shadows a free name. All supported switches compare primitive
string labels with strict equality. Incorrect nested assertions prevent
the surrounding Script from being proved.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

abbrev Formals := List (String × V)

def bind : List String → List V → Formals
  | [],_ => []
  | x::xs,[] => (x,.undef)::bind xs []
  | x::xs,v::vs => (x,v)::bind xs vs

def lookup (h : Memory) (params : Formals) (x : String) :=
  params.lookup x <|> IteratorTrace.localValue h x

theorem formal {h} {f : Formals} {x v} (found : f.lookup x = some v) :
    lookup h f x = some v := by
  rw [lookup,found]
  rfl

def value (h : Memory) (params : Formals) : Leaf → Option V
  | .literal d => some (.primitive d)
  | .localVar x => lookup h params x

def compute (a b : V) (op : Binary) : Option V := do
  let .primitive (.number x) := a | none
  let .primitive (.number y) := b | none
  match op with
  | .lt => return .primitive (.flag (x.lt y))
  | .gt => return .primitive (.flag (x.gt y))
  | .ne => return .primitive (.flag (!x.strictEqual y))
  | .mul => return .primitive (.number (← Compound.ArithmeticNumber.product x y))

def term (h : Memory) (params : Formals) : Term → Option Response
  | .single x => do return (.normal (← value h params x),h)
  | .binary x op y => do
    let a ← value h params x
    let b ← value h params y
    return (.normal (← compute a b op),h)
  | .many xs => do
    let vs ← xs.mapM (value h params)
    return IteratorTrace.array h (vs.map some)

def check (h : Memory) (params : Formals) (x : String) (expected : Leaf) : Bool :=
  match lookup h params x, value h params expected with
  | some v, some w => decide (v = w)
  | _,_ => false

theorem check_iff {h params x expected} :
    check h params x expected = true ↔
      ∃ v, lookup h params x = some v ∧ value h params expected = some v := by
  unfold check
  cases got : lookup h params x with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,bad,_⟩;cases bad
  | some v =>
    cases val : value h params expected with
    | none =>
      constructor
      · intro bad;cases bad
      · rintro ⟨_,_,bad⟩;cases bad
    | some w =>
      constructor
      · intro ok
        cases of_decide_eq_true ok
        exact ⟨v,rfl,rfl⟩
      · rintro ⟨_,a,b⟩
        cases a
        cases b
        exact decide_eq_true rfl

def increment (h : Memory) (locals : Formals) (x : Option String) : Option Memory := do
  guard (x.all (fun name => (locals.lookup name).isNone))
  IteratorTrace.bump h x

def verify (h : Memory) (p : Formals) (tests : List (String × Leaf)) :=
  tests.all (fun (x,v) => check h p x v)

theorem verified {h p tests} (ok : verify h p tests = true)
    {x v} (member : (x,v) ∈ tests) :
    ∃ d, lookup h p x = some d ∧ value h p v = some d := by
  induction tests with
  | nil => cases member
  | cons a more ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases member with
    | head => exact check_iff.mp here
    | tail _ later => exact ih rest later

def choose (v : V) : List Arm → Option Arm
  | [] => none
  | c::cs => if v = .primitive (.text c.label) then some c else choose v cs

def route (h : Memory) (p : Formals) : Option (String × List Arm) → Option (End × Memory)
  | none => some (.pass,h)
  | some (x,branches) => do
    let test ← lookup h p x
    let some arm := choose test branches | return (.raise,h)
    guard (verify h p arm.checks)
    return (arm.exit,← increment h p arm.increment)

def finish (h : Memory) (p : Formals) : End → Option Response
  | .pass => some (.normal .undef,h)
  | .give e => term h p e
  | .raise => some (IteratorTrace.raise h "Error")

def acceptsThis (h : Memory) (p : Formals) (strict : Bool) (f : Callback) : Bool :=
  match f.thisCheck with
  | none => true
  | some x => decide (lookup h p x = some (originalThis strict))

def invokeCallback (h : Memory) (strict : Bool) (f : Callback) (args : List V) :
    Option Response := do
  let p := bind f.params args
  guard (acceptsThis h p strict f)
  let (action,h) ← route h p f.branches
  match action with
  | .pass => finish (← increment h p f.increment) p f.exit
  | _ => finish h p action

theorem tests_this {h strict f args out x} (ok : invokeCallback h strict f args = some out)
    (test : f.thisCheck = some x) (box : Assign.Boxing Cell) :
    ∃ d, lookup h (bind f.params args) x = some d ∧
      ArrayCallback.BindsThis box globalId h strict .undef d h := by
  obtain ⟨_,accepted,_⟩ := unpack ok
  have yes := guarded accepted
  unfold acceptsThis at yes
  rw [test] at yes
  exact ⟨_,of_decide_eq_true yes,this_bound h box strict⟩
end JsProof.Test262.IteratorStream
