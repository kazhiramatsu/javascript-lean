import Test262SmSuperEvalContext

/-!
Construct both accessor pairs and the base methods. The body of the eval setter sees the formal v. Unsupported calls are outside the success proof, which also requires the full independent eval derivations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)

namespace Getter

def parent0 := TargetSuper.proto (some 0) 9
def parent1 := putMethod parent0 "getValue" 10
def parent2 := putMethod parent1 "setValue" 11
def root := TargetSuper.fresh TargetSuper.origin "base" 0 SmSuperSpread.initial
def one := stack SmSuperSpread.initial [parent1,TargetSuper.constructor "base" 0 1 8,fn 1 "getValue" 0]
def parent := stack SmSuperSpread.initial
  [parent2,TargetSuper.constructor "base" 0 1 8,fn 1 "getValue" 0,fn 1 "setValue" 1]
def h0 := TargetSuper.proto (some 8) 13
def h1 := h0.put (key "a") (.accessor (some 14) none false true)
def h2 := h1.put (key "a") (.accessor (some 14) (some 15) false true)
def h3 := h2.put (key "b") (.accessor (some 16) none false true)
def h4 := h3.put (key "b") (.accessor (some 16) (some 17) false true)
def home := putMethod h4 "test" 18
def layout (o : Object) (fs : List Object) := stack parent ([o,TargetSuper.constructor "derived" 0 9 12] ++ fs)
def ga := fn 1 "get a" 0
def sa := fn 1 "set a" 1
def gb := fn 1 "get b" 0
def sb := fn 1 "set b" 1
def decl := layout h0 []
def stage1 := layout h1 [ga]
def stage2 := layout h2 [ga,sa]
def stage3 := layout h3 [ga,sa,gb]
def stage4 := layout h4 [ga,sa,gb,sb]
def ready := layout home [ga,sa,gb,sb,fn 1 "test" 0]
def before := enter ready 12
def recv : V := .object 19
def prop := key "_prop"
def assigned (v : V) := before.setNode 19 ((SmSuperDelete.receiver 12).put prop (.fresh v))
def after (n : Nat) := assigned (num n)

structure Built : Prop where
  read : Creates root 8 parent0 "getValue" 0 one
  write : Creates one 8 parent1 "setValue" 1 parent
  inherits : SmSuperSpread.Defined 9 parent "derived" 0 decl
  getA : ClassDefinition.Defined (decl.allocate ga).2 12 (key "a") (.accessor (some 14) none false true) stage1
  setA : ClassDefinition.Defined (stage1.allocate sa).2 12 (key "a")
    (.accessor (some 14) (some 15) false true) stage2
  getB : ClassDefinition.Defined (stage2.allocate gb).2 12 (key "b") (.accessor (some 16) none false true) stage3
  setB : ClassDefinition.Defined (stage3.allocate sb).2 12 (key "b")
    (.accessor (some 16) (some 17) false true) stage4
  test : Creates stage4 12 h4 "test" 0 ready
  ctor : SmSuperHome.Constructed 9 13 ready before
  called : Finds before 19 "test" 18 2

theorem built : Built :=
  ⟨creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,⟨rfl,rfl⟩,ClassDefinition.install_iff.mp rfl,
    ClassDefinition.install_iff.mp rfl,ClassDefinition.install_iff.mp rfl,ClassDefinition.install_iff.mp rfl,
    creates rfl rfl rfl rfl,SmSuperHome.construct (name:="derived") (proto:=12) rfl rfl,get_iff.mpr rfl⟩

def owner : Scope := ⟨12,19,true⟩
def invoke (args : List V) (h : Store) (f actual : V) : Option (Outcome Unit V) := do
  match f,actual,args with
  | .object 10,.object i,[] => Objects.get deny h i prop actual 4
  | .object 11,.object i,[v] => do
    let (.normal true,t) ← Objects.set deny h i prop v actual 4 | none
    pure (.normal .undef,t)
  | _,_,_ => none

def run (arg : Option V) : Body := fun scope cmd =>
  match cmd,arg with
  | .get,none => SuperRef.call hooks scope.home (constant (.object scope.self))
      (constant (str "getValue")) (invoke [])
  | .set,some v => SuperRef.call hooks scope.home (constant (.object scope.self))
      (constant (str "setValue")) (invoke [v])
  | _,_ => fun _ => none

def calls (p : Access) : Calls Unit := fun f self args h =>
  let deny := (Completion.typeError,h)
  match f,self,args with
  | 14,.object 19,[] => (run none owner .get h).getD deny
  | 15,.object 19,[v] => (run (some v) owner .set h).getD deny
  | 16,.object 19,[] =>
    match dynamic owner (run none) p.reader h with
    | some (.normal v,t) => (.normal v,t)
    | _ => deny
  | 17,.object 19,[v] =>
    match dynamic owner (run (some v)) p.writer h with
    | some (.normal _,t) => (.normal .undef,t)
    | _ => deny
  | _,_,_ => deny

end Getter

end JsProof.Test262.SmSuperEval
