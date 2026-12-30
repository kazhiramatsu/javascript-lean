import Test262SmSuperRefusalLaw

/-!
Object.defineProperty defaults omitted attributes to false and the value to undefined. Class code throws despite the outer sloppy Script. The object-literal method silently fails and discards the expression result. A strict Script cannot reach the final assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRefusal
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

namespace Inherited
def fields : Properties.Fields := {writable:=some false}
def root := FunctionNew.root.put (key "prop") fields.complete
def locked := SmSuperAbsent.start.setNode 0 root
def cl (name : String) := TargetSuper.fresh TargetSuper.origin name 0 locked
def instanceOf (name : String) := enter (cl name) 11
def test (name : String) := stack (instanceOf name) [issue,methodObject "test" 16,fn 1 "test" 0]
def constructor (n : Nat) : FunctionNew.Base.Body Unit := fun i => Assignment.run (action true 11 i "prop" (num n))

structure Trace (name : String) (a b : Nat) : Prop where
  initial : Finds SmSuperAbsent.start 2 "prototype" 0 1
  definition : Properties.Applies .object SmSuperAbsent.start 0 (key "prop") fields
    (.normal (.object 0),locked)
  descriptor : fields.complete = .data .undef false false false
  constructor : Fails (instanceOf name) 11 13 "prop" (num a)
  attempt : FunctionNew.Base.Constructed deny (Inherited.constructor a) 0 12 1 (cl name)
    (.typeError,instanceOf name)
  assertion : Caught true (instanceOf name)
  literal : SmSuperDelete.Named.Literal (after (instanceOf name)) (test name) 15 "test" 0
  method : Finds (test name) 15 "test" 16 1
  second : Fails (test name) 15 15 "prop" (num b)
  silent : Assignment.Executes (action false 15 15 "prop" (num b)) (test name)
    (.normal (num b),test name)
  noNewSlot : (methodObject "test" 16).own (key "prop") = none
  final : Get deny (test name) 0 (key "prop") (.object 0) 1 (.normal .undef,test name)

theorem run (name : String) (a b : Nat) : Trace name a b := by
  have classFail : Fails (instanceOf name) 11 13 "prop" (num a) :=
    readonly (o:=TargetSuper.proto (some 0) 12) (r:=root) (old:=.undef)
      (config:=false) (enum:=false) rfl rfl rfl rfl
  have methodFail : Fails (test name) 15 15 "prop" (num b) :=
    readonly (o:=methodObject "test" 16) (r:=root) (old:=.undef)
      (config:=false) (enum:=false) rfl rfl rfl rfl
  have ctor : FunctionNew.Base.Constructed deny (constructor a) 0 12 1 (cl name)
      (.typeError,instanceOf name) :=
    .entered (out:=(.typeError,instanceOf name)) (i:=13) (value:=.object 11) (t:=cl name)
      (u:=instanceOf name) (get_iff.mpr rfl) rfl classFail.strict
  exact ⟨get_iff.mpr rfl,Properties.applyOne_iff.mp rfl,rfl,classFail,ctor,caught _ rfl,
    SmSuperDelete.Named.creates _ _ _,get_iff.mpr rfl,methodFail,methodFail.eval false,rfl,
    get_iff.mpr rfl⟩

theorem strict_stops {name a b} (ok : Trace name a b) (v : V) (t : Store) :
    ¬ Assignment.Executes (action true 15 15 "prop" (num b)) (test name) (.normal v,t) := by
  intro step
  have err := ok.second.strict
  rw [Assignment.run_iff.mpr step] at err
  cases err
end Inherited

end JsProof.Test262.SmSuperRefusal
