import ObjectDataViewAllocation
import ObjectDefineOwn
import Test262DataViewResize

/-! One fresh buffer, an ordinary function or bound ordinary function
as newTarget, and a fresh descriptor. Fixed SharedArrayBuffer here
has no other agents. The only host action is detaching an ordinary
ArrayBuffer. The same state also records conversion and getter effects. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConstruct
open Objects DataViews Construction Resizable

inductive Buffer where
  | regular | shared | resizable (maximum : Nat) (tag : Values.Text)
  deriving Repr, Lean.ToExpr

inductive Answer where
  | null | range | type | test | size (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | raise | detach
  | resize (n : Nat) (success failure : Option Answer)
  deriving Repr, Lean.ToExpr

inductive Target where
  | write (object : Bool)
  | getter (action : Action)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | thrown (error : Answer)
  | captured
  | prototype (ctorObject custom : Bool)
  | length (ctorObject : Bool) (size : Option Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Buffer
  initial : Nat
  target : Target
  offset : Nat
  viaObject : Bool
  count : Option Nat
  expected : Expect
  called : Option Bool := none
  deriving Repr, Lean.ToExpr

def Program.host (p : Program) : Bool :=
  match p.target with
  | .getter .detach => true
  | _ => false

def Program.maximum (p : Program) :=
  match p.kind with
  | .resizable n _ => n
  | _ => p.initial

def Program.variableLength (p : Program) : Bool :=
  match p.kind with
  | .resizable .. => true
  | _ => false

def Program.applicable (p : Program) : Bool :=
  match p.target with
  | .getter .detach => match p.kind with
    | .regular => true
    | _ => false
  | .getter (.resize ..) => p.variableLength
  | _ => true

def Program.header (p : Program) : Bool :=
  match p.kind with
  | .resizable _ tag => decide (tag = Assignments.ascii "function")
  | _ => true

def Program.valid (p : Program) : Bool :=
  (p.header && p.applicable) &&
    decide (p.initial ≤ p.maximum ∧ p.maximum ≤ 4096 ∧ p.offset ≤ 4096 ∧ p.count.getD 0 ≤ 4096)

structure Region where
  block : Block
  detached : Bool := false
  called : Bool := false
  reads : Nat := 0
  expected : Option Answer := none

abbrev State := Heap Region

def Program.start (p : Program) : Region :=
  {block := ⟨p.initial,p.maximum,zeros⟩}

-- The projection retains the links and properties read by the script.
-- Missing intrinsic properties are not available for arbitrary reads.
def root : ObjectId := 0
def objectCtor : ObjectId := 1
def defaultProto : ObjectId := 2
def viewCtor : ObjectId := 3
def custom : ObjectId := 4
def functionProto : ObjectId := 5
def getter : ObjectId := 6
def target : ObjectId := 7
def buffer : ObjectId := 8
def exception : ObjectId := 9
def originalProto : ObjectId := 10
def offsetObject : ObjectId := 11
def conversion : ObjectId := 12

def protoKey := Key.string (Assignments.ascii "prototype")
def ctorKey := Key.string (Assignments.ascii "constructor")
def valueKey := Key.string (Assignments.ascii "valueOf")

def parent (o : ObjectId) : Object := {prototype := some o}

def holder (d : Descriptor) := (parent functionProto).put protoKey d

def replacement (object : Bool) := if object then Value.object custom else .primitive .null

def installed : Target → Object
  | .write obj => holder (.data (replacement obj) true false false)
  | .getter _ => holder (.accessor (some getter) none false false)

def projection (fn : Object) (reg : Region) : State :=
  ⟨[({} : Object).put ctorKey (.data (.object objectCtor) true false true),
    parent functionProto,
    (parent root).put ctorKey (.data (.object viewCtor) true false true),
    (parent functionProto).put protoKey (.data (.object defaultProto) false false false),
    parent root, parent root, parent functionProto, fn, parent root, parent root, parent root,
    (parent root).put valueKey (.fresh (.object conversion)), parent functionProto],reg⟩

def Program.heap (p : Program) := projection (installed p.target) p.start

theorem assignment (obj : Bool) (reg : Region) (call : Calls Region) :
    Set call (projection (holder (.data (.object originalProto) true false false)) reg)
      target protoKey (replacement obj) (.object target) 1
      (.normal true,projection (installed (.write obj)) reg) := set_iff.mpr rfl

theorem bound_descriptor (act : Action) :
    (parent functionProto).own protoKey = none ∧
    Objects.Properties.Applied (parent functionProto) protoKey
      {getter := some (some getter)} (installed (.getter act)) :=
  ⟨rfl,Objects.Properties.define_iff.mp rfl⟩

def update (reg : Region) (size : Nat) (resources : Bool) (yes no : Option Answer) : Region :=
  let (ok,block) := resize buffer reg.block size resources
  {reg with block, expected := if ok then yes else no}

def applyAction (act : Action) (resources : Bool) (h : State) : Objects.Outcome Region Objects.Value :=
  let r := {h.extra with reads := h.extra.reads + 1}
  match act with
  | .raise => (.throwValue (.object exception),{h with extra := r})
  | .detach => (.normal (.object defaultProto),{h with extra := {r with detached := true}})
  | .resize n yes no => (.normal .undef,{h with extra := update r n resources yes no})

def dispatch (p : Program) (resources : Bool) : Calls Region :=
  fun fn self args h =>
    if fn = getter ∧ self = .object target ∧ args = [] then
      match p.target with
      | .getter a => applyAction a resources h
      | .write _ => (.typeError,h)
    else if fn = conversion ∧ self = .object offsetObject ∧ args = [] then
      (.normal (.primitive (.number (Values.Number.ofNat p.offset))),
        {h with extra := {h.extra with called := true}})
    else (.typeError,h)

def property (p : Program) (resources : Bool) (h : State) :=
  Objects.get (dispatch p resources) h target protoKey (.object target) 1

theorem getter_get {p : Program} (kind : p.target = .getter act) (r : Region) (resources : Bool) :
    let h := projection (installed p.target) r
    Get (dispatch p resources) h target protoKey (.object target) 1 (applyAction act resources h) := by
  dsimp only
  apply get_iff.mpr
  rw [kind]
  change some (dispatch p resources getter (.object target) [] _) = _
  rw [dispatch,ite_eq_left (by decide),kind]

theorem data_get {p : Program} (kind : p.target = .write obj) (r : Region) (resources : Bool) :
    let h := projection (installed p.target) r
    Get (dispatch p resources) h target protoKey (.object target) 1 (.normal (replacement obj),h) := by
  dsimp only
  rw [kind]
  exact get_iff.mpr rfl

end JsProof.Test262.DataViewConstruct
