import Test262StringFlagsDispatch

/-! A nonempty sequence of whole assertions. Each literal is created at
its occurrence. Installing a prototype override before a literal and
installing an own override after a literal have different evaluation
orders and different receivers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11000

namespace JsProof.Test262.StringFlags
open Values (Text Datum)
open Objects
open StringScripts (Expected)

def permits (n : Nat) :=
  decide (n = 46 ∨ (48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 90) ∨ (97 ≤ n ∧ n ≤ 122))

def legal : Text → Bool
  | [] => true
  | c :: cs => RegExpFlags.order.any (fun f => f.unit == c) && !cs.contains c && legal cs

structure Literal where
  body : Nat
  codes : Text
  deriving Repr, Lean.ToExpr

def Literal.valid (rx : Literal) :=
  permits rx.body && legal rx.codes && !(rx.codes.contains 117 && rx.codes.contains 118)

inductive Update where
  | none
  | own (change : Change)
  | inherited (change : Change)
  deriving Repr, Lean.ToExpr

def setup (r : Realm) (rx : Literal) : Update → Option (ObjectId × Realm)
  | .none => some (create r rx.codes)
  | .own change => do
    let (i,t) := create r rx.codes
    return (i,← alter t i change)
  | .inherited change => do
    let t ← alter r prototype change
    return create t rx.codes

def Allocated (r : Realm) (rx : Literal) (i : ObjectId) (t : Realm) :=
  create r rx.codes = (i,t) ∧ r.heap.node i = none ∧ t.heap.node i = some literal ∧
    original t.scope i = some rx.codes

theorem allocated (r : Realm) (rx : Literal) :
    Allocated r rx (create r rx.codes).1 (create r rx.codes).2 :=
  ⟨rfl,(fresh r rx.codes).1,(fresh r rx.codes).2.1,(fresh r rx.codes).2.2.1⟩

inductive Prepared (r : Realm) (rx : Literal) : Update → ObjectId → Realm → Prop where
  | direct : Allocated r rx i t → Prepared r rx .none i t
  | own : Allocated r rx i t → Altered t i change u → Prepared r rx (.own change) i u
  | inherited : Altered r prototype change t → Allocated t rx i u →
      Prepared r rx (.inherited change) i u

theorem prepared (ok : setup r rx update = some (i,t)) : Prepared r rx update i t := by
  cases update with
  | none =>
    have eq := Option.some.inj ok
    have f := allocated r rx
    rw [eq] at f
    exact .direct f
  | own c =>
    obtain ⟨w,hit,finish⟩ := Assign.bind_some_iff.mp ok
    cases finish
    exact .own (allocated r rx) (altered hit)
  | inherited =>
    obtain ⟨w,hit,finish⟩ := Assign.bind_some_iff.mp ok
    have f := allocated w rx
    rw [Option.some.inj finish] at f
    exact .inherited (altered hit) f

structure Block where
  rx : Literal
  update : Update
  method : Strings.Protocol.Method
  subject : Text
  extra : Datum
  expected : Expected
  deriving Repr, Lean.ToExpr

def Block.input (b : Block) (i : ObjectId) : Strings.Protocol.Input :=
  ⟨b.method,.primitive (.text b.subject),.object i,.primitive b.extra⟩

def step (r : Realm) (b : Block) : Option Realm :=
  if b.rx.valid && b.method.global then do
    let (i,t) ← setup r b.rx b.update
    dispatch t (b.input i) b.expected
  else none

def Step (r : Realm) (b : Block) (u : Realm) :=
  b.rx.valid = true ∧ b.method.global = true ∧
  ∃ i t, Prepared r b.rx b.update i t ∧ Dispatched t (b.input i) b.expected u

theorem stepped (hit : step r b = some u) : Step r b u := by
  rw [step] at hit
  split at hit
  next yes =>
    obtain ⟨valid,global⟩ := (Bool.and_eq_true ..).mp yes
    obtain ⟨⟨i,t⟩,start,ran⟩ := Assign.bind_some_iff.mp hit
    exact ⟨valid,global,i,t,prepared start,dispatched ran⟩
  next => cases hit

abbrev Program := List Block

def run : Program → Realm → Option Realm
  | [],r => some r
  | b :: bs,r => do run bs (← step r b)

inductive Runs : Program → Realm → Realm → Prop where
  | nil : Runs [] r r
  | cons : Step r b t → Runs bs t u → Runs (b :: bs) r u

theorem runs (ok : run bs r = some u) : Runs bs r u := by
  induction bs generalizing r with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨_,beginning,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped beginning) (ih rest)

def check (p : Program) := !p.isEmpty && (run p initial).isSome
def Verified (p : Program) := p.isEmpty = false ∧ ∃ u, Runs p initial u

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1,?_⟩
  cases hit : run p initial with
  | none => rw [hit] at ok; cases ok.2
  | some u => exact ⟨u,runs hit⟩

end JsProof.Test262.StringFlags
