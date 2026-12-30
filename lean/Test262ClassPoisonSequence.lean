import Test262ClassPoisonHeap

/-!
The class declaration creates uninitialized lexical bindings. The var initializer uses ordinary global properties. The groups check both untouched own-property observations before the four intercepted calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassPoison
open JsProof.Objects
open GeneratorMeta (V key str num flag ascii)
open FunctionAccess (Log Layout property parent poison invoke)
open FunctionNew (Store deny)
open TargetSuper (proto constructor fresh origin)

def nameOf (child : Bool) := key (if child then "SubClass" else "BaseClass")

def reserve (strict expr : Bool) : Option TopLevel.Env := do
  let kind := if expr then TopLevel.Kind.variable else .mutable
  let first ← TopLevel.Env.declare ⟨{},[]⟩ (.script strict) (nameOf false) kind
  first.declare (.script strict) (nameOf true) kind

def init (strict expr child : Bool) (e : TopLevel.Env) :=
  if expr then e.assign (.script strict) (nameOf child) (.object (subject child))
  else e.initialize (nameOf child) (.object (subject child))

def Names (strict expr : Bool) : Prop :=
  ∃ ready base both,
    reserve strict expr = some ready ∧
    init strict expr false ready = some base ∧
    base.read (.script strict) (nameOf false) = some (.object 7) ∧
    base.read (.script strict) (nameOf true) = (if expr then some .undef else none) ∧
    init strict expr true base = some both ∧
    both.read (.script strict) (nameOf false) = some (.object 7) ∧
    both.read (.script strict) (nameOf true) = some (.object 11) ∧
    (∀ x, both.target.own (nameOf x) =
      if expr then some (TopLevel.varProperty (.object (subject x))) else none)

theorem declarations (strict expr : Bool) : Names strict expr := by
  cases expr <;> exact ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by intro x;cases x <;> rfl⟩

structure Expectations where
  caller : Bool
  arguments : Bool
  deriving Repr, Lean.ToExpr

def Expectations.good (e : Expectations) := !e.caller && !e.arguments

def round (a : Layout) (child : Bool) (k : FunctionAccess.Field) (id : ObjectId)
    (log : Log) := writeLog a child k id (readLog a child k log)

def after (a : Layout) (child : Bool) (log : Log) :=
  round a child .arguments (first child+1) (round a child .caller (first child) log)

def Trap (a : Layout) (child : Bool) (k : FunctionAccess.Field) (before stop : Point)
    (id : ObjectId) (log : Log) :=
  let idFn := subject child
  let checked := readLog a child k log
  Get invoke (current a child before log) idFn (property k) (.object idFn) (depth child)
      (.typeError,current a child before checked) ∧
  (current a child before checked).allocate rhs = (id,current a child stop checked) ∧
  Set invoke (current a child stop checked) idFn (property k) (.object id) (.object idFn)
    (depth child) (.typeError,current a child stop (round a child k id log)) ∧
  ((current a child stop (round a child k id log)).node idFn = some (declaration child))

structure Group (a : Layout) (child : Bool) (expect : Expectations) (log : Log) : Prop where
  existsHere : (current a child .start log).node (subject child) = some (declaration child)
  hasCaller : ((declaration child).own (property .caller)).isSome = expect.caller
  hasArguments : ((declaration child).own (property .arguments)).isSome = expect.arguments
  caller : Trap a child .caller .start .afterCaller (first child) log
  arguments : Trap a child .arguments .afterCaller .afterBoth (first child+1)
    (round a child .caller (first child) log)
  count : (after a child log).length = log.length + 4

theorem group_iff (a : Layout) (child : Bool) (e : Expectations) (log : Log) :
    Group a child e log ↔ e.good = true := by
  have right : (after a child log).length = log.length + 4 := by
    simp only [after,round,writeLog,readLog,List.length_append,List.length_cons,List.length_nil]
  constructor
  · intro group
    rw [Expectations.good,← group.hasCaller,← group.hasArguments,missing,missing]
    rfl
  · intro ok
    obtain ⟨c,b⟩ := Bool.and_eq_true _ _ |>.mp ok
    refine ⟨(location ..).1,?_,?_,?_,?_,right⟩
    · rw [missing];cases h : e.caller <;> first | rfl | rw [h] at c; cases c
    · rw [missing];cases h : e.arguments <;> first | rfl | rw [h] at b; cases b
    · exact ⟨get_restricted ..,by cases child <;> rfl,set_restricted ..,(location ..).1⟩
    · exact ⟨get_restricted ..,by cases child <;> rfl,set_restricted ..,(location ..).1⟩

structure Sequence (a : Layout) (expr strict : Bool) (b c : Expectations) : Prop where
  names : Names strict expr
  base : Group a false b []
  selected : TargetSuper.extendsFrom (parentDone a) 7 6
  ctor : (derived a).node 11 = some (declaration true)
  proto : (derived a).node 10 = some (TargetSuper.proto (some 6) 11)
  child : Group a true c (after a false [])
  log : (after a true (after a false [])).length = 8

theorem sequence_iff (a : Layout) (expr strict : Bool) (b c : Expectations) :
    Sequence a expr strict b c ↔ (b.good && c.good) = true := by
  rw [Bool.and_eq_true]
  constructor
  · intro group
    exact ⟨(group_iff ..).mp group.base,(group_iff ..).mp group.child⟩
  · rintro ⟨b,c⟩
    exact ⟨declarations ..,(group_iff ..).mpr b,(chains a).1,(chains a).2.2.1,
      (chains a).2.1,(group_iff ..).mpr c,rfl⟩

end JsProof.Test262.ClassPoison
