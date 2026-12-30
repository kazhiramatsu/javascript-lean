import Test262SmClassDirectRead

/-!
Unlike invoking a non-callable, invoking an explicit class constructor reaches [[Call]] and rejects before binding this or executing the body. The six fresh TypeErrors are checked by the shared harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassDirect
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)

open SmSuperDispatch (number)

open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmSuperDispatch (Invoked)
open ClassDefinition (Parent)


-- Explicit class methods are ECMAScript function objects. Their
-- [[Call]] checks [[IsClassConstructor]] before OrdinaryCallBindThis.
abbrev Continuation := Store → Nat → V → List V → Option (Outcome Unit V)
def prepare (callee : Nat) (args : List V) : Frame := ⟨callee,none,args,none⟩

def enter (marked : Bool) (proceed : Continuation) : Continuation := fun h f self args =>
  if marked then some (.typeError,h) else proceed h f self args

def classOps (ctor : Nat) (proceed : Continuation) : Invocation.Operations Unit :=
  {SmClassReject.onDefault ctor with call:=enter true proceed}

theorem blocked (h : Store) (ctor : Nat) (self : V) (args : List V) (proceed : Continuation) :
    getNewTarget [some (prepare ctor args)] = some .undef ∧
    (prepare ctor args).receiver = none ∧
    Invocation.apply (classOps ctor proceed) h self args (.object ctor) = some (.typeError,h) ∧
    enter false proceed h ctor self args = proceed h ctor self args := by
  exact ⟨rfl,rfl,Invocation.apply_iff.mpr (.called (decide_eq_true rfl) rfl),rfl⟩

structure Direct (h : Store) (name : String) (parent proto fn : Nat) : Prop where
  created : h.node fn = some (TargetSuper.constructor name 0 parent proto)
  home : Get deny h proto (key "constructor") (.object proto) 1 (.normal (.object fn),h)
  dispatch : ∀ body, CallSequence.Dispatched (classOps fn body) h
    (SmClassReject.callee (.object fn)) [] (.typeError,h)

theorem direct (h : Store) (name : String) (parent : Parent) :
    let p := h.nodes.length
    let u := TargetSuper.fresh parent name 0 h
    Direct u name parent.ctor p (p+1) := by
  intro p u
  obtain ⟨_,_,node,made,_⟩ := TargetSuper.materialized parent name 0 h
  exact ⟨made,⟨_,.own node rfl,.data⟩,fun body =>
    .normal rfl (.normal rfl (Invocation.apply_iff.mp (blocked u (p+1) .undef [] body).2.2.1))⟩

def parent : Parent := ⟨5,some 4⟩
def first (a : String) := TargetSuper.fresh TargetSuper.origin a 0 FunctionNew.start
def rootPair (a b : String) := TargetSuper.fresh parent b 0 (first a)
def add (h : Store) (x : String) := TargetSuper.fresh TargetSuper.origin x 0 h
def sub (h : Store) (x : String) := TargetSuper.fresh parent x 0 h

structure Six (a b c d : String) : Prop where
  firstCall : Direct (first a) a 1 4 5
  heritage : TargetSuper.extendsFrom (first a) 5 4
  secondCall : Direct (rootPair a b) b 5 6 7
  anonymous : Direct (add (rootPair a b) "") "" 1 8 9
  extendsA : TargetSuper.extendsFrom (add (rootPair a b) "") 5 4
  anonymousChild : Direct (sub (add (rootPair a b) "") "") "" 5 10 11
  named : Direct (add (sub (add (rootPair a b) "") "") c) c 1 12 13
  extendsAgain : TargetSuper.extendsFrom (add (sub (add (rootPair a b) "") "") c) 5 4
  namedChild : Direct (sub (add (sub (add (rootPair a b) "") "") c) d) d 5 14 15
  caught : ∃ t, SmClassReject.Caught 6 HarnessSelf.initial t ∧
    t.nodes.length = HarnessSelf.initial.nodes.length + 6

theorem denied (a b c d : String) : Six a b c d := by
  obtain ⟨t,caught⟩ := SmClassReject.checked 6 SmIntrinsicError.initial
  exact ⟨direct _ _ _,TargetSuper.heritage rfl,direct _ _ _,direct _ _ _,
    TargetSuper.heritage rfl,direct _ _ _,direct _ _ _,
    TargetSuper.heritage rfl,direct _ _ _,t,caught,caught.post.1⟩

end JsProof.Test262.SmClassDirect
