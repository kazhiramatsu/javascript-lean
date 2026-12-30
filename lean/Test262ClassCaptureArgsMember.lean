import Test262ClassCaptureArgsTimeline

/-!
Method dispatch preserves the instance as receiver. Getter and setter frames are distinct. For function-only cases the same payload comparison and invocation algebra apply without method lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassCaptureArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)


namespace Methods

def first := (TargetSuper.proto (some 0) 3).put (key "method") (.data (.object 4) true false true)
def slot := key "accessor"
def readPart : Properties.Fields :=
  {getter := some (some 5),enumerable := some false,configurable := some true}
def writePart : Properties.Fields :=
  {setter := some (some 6),enumerable := some false,configurable := some true}
def getter := first.put slot (.accessor (some 5) none false true)
def pair := getter.put slot (.accessor (some 5) (some 6) false true)
def prototype :=
  (pair.put (key "gen") (.data (.object 7) true false true)).put (key "async")
    (.data (.object 8) true false true)

theorem merged :
    Properties.Applied first slot readPart getter ∧
    Properties.Applied getter slot writePart pair ∧
    prototype.own slot = some (.accessor (some 5) (some 6) false true) :=
  ⟨Properties.define_iff.mp rfl,Properties.define_iff.mp rfl,rfl⟩

structure Call where
  id : ObjectId
  self : V
  inputs : List V
  deriving Repr

abbrev Log := List Call
abbrev Store := Heap Log

def invoke : Calls Log := fun i self vs h =>
  (.normal .undef,{h with extra := h.extra ++ [⟨i,self,vs⟩]})

def initial : Store :=
  ⟨[{}, {prototype := some 0},prototype,TargetSuper.constructor "" 0 1 2,
    GeneratorMeta.fn 1 "method" 1,GeneratorMeta.fn 1 "get accessor" 0,
    GeneratorMeta.fn 1 "set accessor" 1,GeneratorMeta.fn 1 "gen" 1,GeneratorMeta.fn 1 "async" 1],[]⟩

def blankBody : FunctionNew.Base.Body Log := fun _ h => some (.normal .undef,h)
def instanceHeap (log : Log) : Store :=
  ⟨initial.nodes ++ [{prototype := some 2}],log⟩

theorem constructed :
    FunctionNew.Base.Constructed invoke blankBody 0 3 1 initial
      (.normal (.object 9),instanceHeap []) :=
  FunctionNew.Base.construct_iff.mp rfl

def name : Role → String
  | .regular => "method"
  | .getter | .setter => "accessor"
  | .generator => "gen"
  | .asynchronous => "async"

def fn : Role → Nat
  | .regular => 4
  | .getter => 5
  | .setter => 6
  | .generator => 7
  | .asynchronous => 8

def receiver : V := .object 9
def push (log : Log) (r : Role) (s : Option Text) :=
  log ++ [Call.mk (fn r) receiver (args s)]

def Dispatch (r : Role) (s : Option Text) (log next : Log) : Prop :=
  match r with
  | .getter =>
    Get invoke (instanceHeap log) 9 slot receiver 2 (.normal .undef,instanceHeap next)
  | .setter =>
    ∃ v, args s = [v] ∧
      Set invoke (instanceHeap log) 9 slot v receiver 2 (.normal true,instanceHeap next)
  | k =>
    Get invoke (instanceHeap log) 9 (key (name k)) receiver 2
      (.normal (.object (fn k)),instanceHeap log) ∧ next = push log k s

theorem dispatched {r : Role} {s} (arityOK : (args s).length = arity r) (log : Log) :
    Dispatch r s log (push log r s) := by
  cases r with
  | getter =>
    cases s with
    | none => exact get_iff.mpr rfl
    | some => cases arityOK
  | setter =>
    cases s with
    | none => cases arityOK
    | some => exact ⟨_,rfl,set_iff.mpr rfl⟩
  | _ => exact ⟨get_iff.mpr rfl,rfl⟩

end Methods

def required : Bool → List Role
  | false => [.regular,.generator,.asynchronous]
  | true => [.regular,.getter,.setter,.generator,.asynchronous]

structure Invocation where
  role : Role
  supplied : Option Text
  body : Option Text
  parameter : Option Text
  deriving Repr, Lean.ToExpr

def allowed (a : Invocation) : Bool :=
  decide ((args a.supplied).length = arity a.role ∧ a.body = a.supplied ∧
    a.parameter = a.supplied)

structure Checked (a : Invocation) : Prop where
  ran : matched a.role a.supplied
  body : comparison a.body a.supplied
  formal : a.role ≠ .getter → comparison a.parameter a.supplied
  skipped : a.role = .getter → a.parameter = none ∧ a.supplied = none
  capture : a.role ≠ .getter →
    writes a.role = [(.formal,identity a.role),(.body,identity a.role)]
  readOnly : a.role = .getter → writes a.role = [(.body,identity a.role)]

theorem checked {a} : allowed a = true ↔ Checked a := by
  rw [allowed,decide_eq_true_eq]
  constructor
  · rintro ⟨arityOK,body,formal⟩
    refine ⟨captured arityOK,compare_iff.mpr body,fun _ => compare_iff.mpr formal,?_,
      same_actuals _,by intro g; rw [g];rfl⟩
    intro getter
    have empty : a.supplied = none := by
      rw [getter] at arityOK
      cases h : a.supplied with
      | none => rfl
      | some => rw [h] at arityOK;cases arityOK
    exact ⟨formal.trans empty,empty⟩
  · intro seen
    refine ⟨seen.ran.1,compare_iff.mp seen.body,?_⟩
    by_cases e : a.role = .getter
    · exact (seen.skipped e).1.trans (seen.skipped e).2.symm
    · exact compare_iff.mp (seen.formal e)

end JsProof.Test262.ClassCaptureArgs
