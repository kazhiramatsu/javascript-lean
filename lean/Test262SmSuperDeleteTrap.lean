import Test262SmSuperDeleteNamed
import ObjectPrototypeBoundarySet
import ObjectProxyDelete

/-!
The proxy is the next prototype after Object.setPrototypeOf and is visible to the home-object lookup. Contrast the actual ReferenceError with a direct [[Delete]], which would invoke the trap and throw the user-supplied value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDelete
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
open SmSuperDispatch (Invoked Changed)

namespace Named
def second (a b : String) (n : Nat) := stack (thing a b n) [error,go 21,fn 1 "go" 0]
def target (a b : String) (n : Nat) := finishObject (second a b n)
def handler (a b : String) (n : Nat) :=
  stack (target a b n) [literal "deleteProperty" 24,fn 1 "deleteProperty" 1]
def proposal (a b : String) (n : Nat) := ((handler a b n).allocate {}).2
def exotic (i : Nat) := i != 25
def changed := { (go 21) with prototype:=some 25 }
def protectedReceiver (a b : String) (n : Nat) :=
  stack (thing a b n) [error,changed,fn 1 "go" 0,receiver 0,
    literal "deleteProperty" 24,fn 1 "deleteProperty" 1,{}]

def removal (text : Text) : Proxies.Presence.Hooks Unit where
  link _ i := if exotic i then .ordinary else .live 22 23
  method h i := do
    let (.normal (.object f),t) ← Objects.get deny h i (key "deleteProperty") (.object i) 1 | none
    pure (.normal (some f),t)
  call h f self args :=
    if f = 24 ∧ self = .object 23 ∧ args = [.object 22,str "prop"] then
      some (.throwValue (.primitive (.text text)),h)
    else none

structure Protected (strict : Bool) (a b : String) (n : Nat) (text : Text) : Prop where
  ordinary : Literal (after (thing a b n)) (second a b n) 20 "go" 0
  trapSlot : Literal (target a b n) (handler a b n) 23 "deleteProperty" 1
  live : (removal text).link (proposal a b n) 25 = .live 22 23
  stop : Prototypes.Boundary.Follows exotic (proposal a b n) 20 (some 25) 26 false
  change : Prototypes.Boundary.Changes exotic (proposal a b n) 20 (some 25)
    (.normal true,protectedReceiver a b n)
  api : Prototypes.Change.runWith (Prototypes.Boundary.update exotic) .object (proposal a b n)
    (.object 20) (.object 25) = some (.normal (.object 20),protectedReceiver a b n)
  lookup : Finds (protectedReceiver a b n) 20 "go" 21 1
  reject : Raised strict (protectedReceiver a b n) 20 (.object 20) (constant (str "prop")) (str "prop")
    (some 25) (protectedReceiver a b n)
  contrast : Proxies.Removal.Executed (removal text) (protectedReceiver a b n) 25 (key "prop")
    (.throwValue (.primitive (.text text)),protectedReceiver a b n)

theorem protection (strict : Bool) (a b : String) (n : Nat) (text : Text) :
    Protected strict a b n text :=
  ⟨creates _ _ _,creates _ _ _,rfl,.stop (by decide) rfl,Prototypes.Boundary.changed rfl,
    rfl,get_iff.mpr rfl,raised (o:=changed) _ _ rfl rfl rfl rfl,Proxies.Removal.run_iff.mp rfl⟩

def pair3 (a b c : String) (n : Nat) := stack (protectedReceiver a b n)
  [error,TargetSuper.proto (some 7) 28,TargetSuper.constructor c 0 8 27]
def detached (a b c : String) (n : Nat) := stack (protectedReceiver a b n)
  [error,TargetSuper.proto none 28,TargetSuper.constructor c 0 8 27]
def bound (a b c : String) (n : Nat) := stack (detached a b c n) [error,receiver 27]

structure Final (a b c : String) (n : Nat) : Prop where
  linked : SmSuperSpread.Defined 8 (after (protectedReceiver a b n)) c 0 (pair3 a b c n)
  read : Finds (pair3 a b c n) 28 "prototype" 27 1
  detachedPrototype : Changed (pair3 a b c n) 27 none (detached a b c n)
  stopped : Unbound (detached a b c n) 27
  superCall : Invokes (after (detached a b c n)) 28 27
  installed : enter (after (detached a b c n)) 27 = bound a b c n
  reject : Raised true (bound a b c n) 27 (.object 30) (constant (str "prop")) (str "prop") none
    (bound a b c n)
  result : Finished (after (bound a b c n)) 30

theorem finalRun (a b c : String) (n : Nat) : Final a b c n :=
  ⟨⟨rfl,rfl⟩,get_iff.mpr rfl,SmSuperDispatch.update_iff.mp rfl,unbound rfl _,
    invokes (x:=c) rfl,rfl,raised (o:=TargetSuper.proto none 28) _ _ rfl rfl rfl rfl,returns _ _⟩
end Named

end JsProof.Test262.SmSuperDelete
