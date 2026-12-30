import Test262SmSuperAbsentCatch

/-!
Capture the original class instance before the failed call, then two new object literals. The third access reads the local property-name binding in the corresponding activation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAbsent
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

open SmSuperDelete.Named (Literal creates)
def cl (name : String) := TargetSuper.fresh TargetSuper.origin name 0 start
def constructed (name : String) := enter (cl name) 11
def left (name : String) := stack (constructed name) [issue,methodObject name 16,fn 1 name 0]
def right (name : String) := stack (left name) [issue,methodObject name 19,fn 1 name 0]
def localVar (k : Missing) : Object :=
  {properties:=[(key "prop",.fresh (str k.name))]}
def environment (name : String) (k : Missing) :=
  ((right name).allocate (localVar k)).2

def constructor (k : Missing) : FunctionNew.Base.Body Unit :=
  fun i => call 11 (.object i) k

structure MissingCalls (name : String) (first second third : Missing) : Prop where
  home : (cl name).node 11 = some (TargetSuper.proto (some 0) 12)
  failedConstructor : FunctionNew.Base.Constructed deny (constructor first) 0 12 1 (cl name)
    (.typeError,constructed name)
  classRead : Lookup (constructed name) 11 (.object 13) first.name
  catchClass : Caught true (constructed name)
  literal : Literal (after (constructed name)) (left name) 15 name 0
  field : Finds (left name) 15 name 16 1
  named : Lookup (left name) 15 (.object 15) second.name
  catchObject : Caught true (left name)
  computed : Literal (after (left name)) (right name) 18 name 0
  method : Finds (right name) 18 name 19 1
  value : Get deny (environment name third) 20 (key "prop") (.object 20) 1
    (.normal (str third.name),environment name third)
  indirect : Lookup (environment name third) 18 (.object 18) third.name
  catchComputed : Caught true (environment name third)

theorem calls_ok (name : String) (first second third : Missing) : MissingCalls name first second third := by
  have initial : Lookup (constructed name) 11 (.object 13) first.name :=
    missing (o:=TargetSuper.proto (some 0) 12) _ _ rfl rfl rfl
  have named : Lookup (left name) 15 (.object 15) second.name :=
    missing (o:=methodObject name 16) _ _ rfl rfl rfl
  have computed : Lookup (environment name third) 18 (.object 18) third.name :=
    missing (o:=methodObject name 19) _ _ rfl rfl rfl
  have ctor : FunctionNew.Base.Constructed deny (constructor first) 0 12 1 (cl name)
      (.typeError,constructed name) :=
    .entered (out:=(.typeError,constructed name)) (i:=13) (value:=.object 11) (t:=cl name)
      (u:=constructed name) (get_iff.mpr rfl) rfl (initial.failedCall ops)
  have found (h : Store) (i f : Nat) (hit : h.node i = some (methodObject name f)) :
      Finds h i name f 1 := ⟨_,.own hit (Object.own_put ..),.data⟩
  exact ⟨rfl,ctor,initial,caught _ rfl,creates _ _ _,found _ _ _ rfl,named,caught _ rfl,
    creates _ _ _,found _ _ _ rfl,get_iff.mpr rfl,computed,caught _ rfl⟩

end JsProof.Test262.SmSuperAbsent
