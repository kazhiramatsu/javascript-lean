import Test262ForOfResizeCopy

/-!
A fresh typed-array witness is made on every iterator pull.
An invalid view raises TypeError before testing the cursor. The
trigger observes the length after appending an item. There can be
only one resize in a loop and at most twenty successful pulls.
Failure to obtain a finite trace yields no verdict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)

inductive Extent where
  | bytes (n : Nat)
  | twice | half | offset | halfOffset
  deriving DecidableEq, Lean.ToExpr

def Extent.size (w : Nat) : Extent → Nat
  | .bytes n => n
  | .twice => 10*w*2
  | .half => 10*w/2
  | .offset => 2*w
  | .halfOffset => 2*w/2

structure Change where
  after : Nat
  target : Extent
  deriving DecidableEq, Lean.ToExpr

structure Scenario where
  offset : Nat
  fixed : Option Nat
  request : Option Change
  expected : Option (List Nat)
  deriving DecidableEq, Lean.ToExpr

def Scenario.record (p : Scenario) (e : Element) (size : Nat) : Witness :=
  ⟨2,⟨e,0,p.offset*e.bytes,p.fixed⟩,.live size⟩

def Scenario.after (p : Scenario) (e : Element) : Nat :=
  match p.request with
  | some r => r.target.size e.bytes
  | none => 10*e.bytes

structure State where
  index : Nat
  bytes : Nat
  changed : Bool
  values : List Nat
  deriving DecidableEq

def start (e : Element) : State := ⟨0,10*e.bytes,false,[]⟩

def State.bound (s : State) (p : Scenario) (e : Element) :=
  (p.record e s.bytes).length

def State.current (s : State) (p : Scenario) := sample (p.offset+s.index)

/-- Project each element through Number(value) before admitting the
item. The proof at the physical layer relates this projection to the
actual byte load, including the BigInt-to-Number branch. -/
def pull (p : Scenario) (e : Element) (s : State) : Pull × State :=
  match s.bound p e with
  | none => (.failed .typeError,s)
  | some size =>
    if s.index < size then (.item (.num (s.current p)),s) else (.done,s)

def due (p : Scenario) (s : State) : Bool :=
  !s.changed && match p.request with
    | none => false
    | some r => decide (s.values.length+1 = r.after)

def State.next (s : State) (p : Scenario) (e : Element) (x : Nat) : State :=
  ⟨s.index+1,if due p s then p.after e else s.bytes,
    s.changed || due p s,s.values ++ [x]⟩

def completion (p : Scenario) (s : State) : Scalar :=
  match p.request with
  | none => .num (s.values.length+1)
  | some _ => if due p s then .bool true else .undef

def body (p : Scenario) (e : Element) (x : Scalar) (s : State) : Exit × State :=
  match x with
  | .num n => (.normal (some (completion p s)),s.next p e n)
  | _ => (.raised .typeError,s)

def engine (p : Scenario) (e : Element) : Engine State :=
  ⟨pull p e,body p e,⟨fun s => (.absent,s),fun s => (.thrown .typeError,s)⟩⟩

def valid (p : Scenario) (e : Element) : Bool :=
  !(p.record e (10*e.bytes)).outOfBounds && decide (p.after e ≤ 20*e.bytes)

def evaluate (p : Scenario) (e : Element) : Option (Final State) :=
  if valid p e then pump (engine p e) [] 21 .undef (start e) else none

def accepted (p : Scenario) (r : Final State) : Bool :=
  decide (r.state.changed = p.request.isSome) &&
  match p.expected,r.why with
  | some xs,.exhausted => decide (r.state.values = xs)
  | none,.protocol .typeError => r.state.changed
  | _,_ => false

end JsProof.Test262.ForOf.Resize
