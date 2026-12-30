import Test262SmClassCallbackMatch

/-!
Separate heap projections cover the observed intrinsic regexp and the closure environment. A class is callable. Its entry check raises before this binding, argument binding and execution of the body, for arbitrary continuations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassCallback
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)
open SmClassDirect (blocked classOps Continuation)
open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

def Blocked (h : Store) (ctor : Nat) (xs : List V) :=
  (SmClassDirect.prepare ctor xs).receiver = none ∧
  CallTarget.getNewTarget [some (SmClassDirect.prepare ctor xs)] = some .undef ∧
  ∀ body : Continuation, (classOps ctor body).callable h ctor = true ∧
    Invocation.apply (classOps ctor body) h .undef xs (.object ctor) = some (.typeError,h) ∧
    SmClassDirect.enter false body h ctor .undef xs = body h ctor .undef xs

theorem denied (h : Store) (ctor : Nat) (xs : List V) : Blocked h ctor xs :=
  ⟨rfl,rfl,fun body => ⟨decide_eq_true rfl,(blocked h ctor .undef xs body).2.2⟩⟩

def entryMap (v : Text) : Object :=
  {prototype:=some 0, properties:=[(key "a",.fresh (.primitive (.text v)))]}

def installed (p : Program) :=
  TargetSuper.fresh TargetSuper.origin p.replacer 1
    (FunctionNew.start.allocate (entryMap p.replacement)).2

structure Replaced (p : Program) : Prop where
  captured : Get deny (installed p) 4 (key "a") (.object 4) 1
    (.normal (.primitive (.text p.replacement)),installed p)
  native : (installed p).node 6 = some (TargetSuper.constructor p.replacer 1 1 5)
  hit : Matched
  callback : Blocked (installed p) 6 (RegExpReplace.parameters subject material)
  unchanged : ∀ body : Continuation, Invocation.apply (classOps 6 body) (installed p) .undef
    [.primitive (.text [97]),num 0,.primitive (.text [97])] (.object 6) =
      some (.typeError,installed p)

theorem replaced (p : Program) : Replaced p := by
  obtain ⟨_,_,_,ctor,keep⟩ := TargetSuper.materialized TargetSuper.origin p.replacer 1
    (FunctionNew.start.allocate (entryMap p.replacement)).2
  have captured := keep _ _ (FunctionNew.start.node_allocate (entryMap p.replacement))
  exact ⟨⟨_,.own captured rfl,.data⟩,ctor,matched,denied _ _ _,
    fun body => (blocked _ _ _ _ body).2.2.1⟩

end JsProof.Test262.SmClassCallback
