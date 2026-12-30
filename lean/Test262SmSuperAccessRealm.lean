import Test262SmSuperAccessRead

/-!
Allocate the home object, method and lexical arrow. A nested ordinary function interrupts the method search even when the same method remains in the outer environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAccess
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


def hooks : Hooks Unit where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  calls := deny
  toKey _ _ := none

def constant (x : V) : Expression Unit := fun h => some (.normal x,h)

def intrinsic := fn 1 "toString" 0
def root := FunctionNew.root.put (key "toString") (.data (.object 4) true false true)
def start := ((FunctionNew.start.setNode 0 root).allocate intrinsic).2
def method := fn 1 "method" 0
def base (x : String) := TargetSuper.fresh TargetSuper.origin x 0 start
def prepared (x : String) := ((base x).allocate method).2
def home := (TargetSuper.proto (some 0) 6).put (key "method") (ClassDefinition.method 7)
def installed (x : String) := (prepared x).setNode 5 home
def receiver : Object := {prototype:=some 5}
def made (x : String) := ((installed x).allocate receiver).2
def closure := fn 1 "" 0
def heap (x : String) := ((made x).allocate closure).2

def owner : Scope := ⟨5,8,true⟩
def chain : List Environment := [.arrow,.method owner]
def self := constant (.object owner.self)
def index := constant (str "toString")
def pending : SuperRef.Pending := ⟨.object 0,str "toString",.object 8⟩
def loc : SuperRef.Location := ⟨.object 0,key "toString",.object 8⟩

def inherited (scope : Scope) (h : Store) :=
  SuperRef.evaluate hooks scope.home (constant (.object scope.self)) index h

structure Lexical (x : String) : Prop where
  pair : (base x).node 6 = some (TargetSuper.constructor x 0 1 5)
  methodBody : (prepared x).node 7 = some method
  methodSlot : ClassDefinition.Defined (prepared x) 5 (key "method") (ClassDefinition.method 7)
    (installed x)
  construction : FunctionNew.Base.Constructed deny FunctionNew.noop 0 6 1 (installed x)
    (.normal (.object 8),made x)
  get : Get deny (made x) 8 (key "method") (.object 8) 2 (.normal (.object 7),made x)
  capture : (heap x).node 9 = some closure
  arrow : FoundMethod owner chain
  evaluated : FoundMethod owner (.eval::chain)
  correct : SuperRef.resolve 5 self index (heap x) = some (.normal pending,heap x)
  access : SuperRef.Read hooks (heap x) pending (.normal (loc,.object 4),heap x)
  underlying : Get deny (heap x) 0 (key "toString") (.object 8) 1 (.normal (.object 4),heap x)
  left : inherited owner (heap x) = some (.normal (.object 4),heap x)
  right1 : Get deny (heap x) 2 (key "prototype") (.object 2) 1 (.normal (.object 0),heap x)
  right2 : Get deny (heap x) 0 (key "toString") (.object 0) 1 (.normal (.object 4),heap x)
  same : Properties.same (.object 4) (.object 4) = true

theorem lexical (x : String) : Lexical x :=
  ⟨rfl,rfl,ClassDefinition.install_iff.mp rfl,FunctionNew.Base.construct_iff.mp rfl,
   get_iff.mpr rfl,rfl,.lexical .here,.nestedEval (.lexical .here),
   rfl,SuperRef.read_iff.mp rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

def literal : Object := {prototype:=some 0}
def holder := (start.allocate literal).2
def attached := (holder.allocate method).2
def container := attached.setNode 5 (literal.put (key "method") (.fresh (.object 6)))
def localFn := (FunctionNew.ordinary container "" 0).2
def nestedChain (strict : Bool) : List Environment := [.ordinary,.method ⟨5,5,strict⟩]

structure Ordinary (strict : Bool) : Prop where
  slot : ClassDefinition.Defined attached 5 (key "method") (.fresh (.object 6)) container
  selected : Get deny container 5 (key "method") (.object 5) 1 (.normal (.object 6),container)
  scope : FoundMethod ⟨5,5,strict⟩ [.method ⟨5,5,strict⟩]
  inner : localFn.node 8 = some (FunctionNew.ordinaryFunction "" 0 7)
  stopped : seek (.eval::nestedChain strict) = none
  hidden : ∀ s, ¬ FoundMethod s (.eval::nestedChain strict)

theorem ordinary (strict : Bool) : Ordinary strict :=
  ⟨ClassDefinition.install_iff.mp rfl,get_iff.mpr rfl,.here,rfl,rfl,
    fun _ found => by cases SuperMethod.seek_iff.mpr found⟩

end JsProof.Test262.SmSuperAccess
