import Test262SmSuperProxyChainForeign

/-!
Install the local object's own property and method, then link it to the second foreign literal. The foreign method reads the original receiver's property, unavailable on the foreign literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxyChain
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
open Proxies
def secret := key "__secretProp__"
def one (p : Program) := empty.put secret (.fresh (num p.secret))
def two (p : Program) := (one p).put name (.fresh (.object 42))
def middle (p : Program) := ((wrapped p.events).allocate (one p)).2
def layered (p : Program) := stack (wrapped p.events) [two p,fn 1 "method" 0]
def finalHeap (p : Program) :=
  (layered p).setNode 41 {two p with prototype:=some 39}

def readSecret (h : Store) (f actual : V) :=
  match f,actual with
  | .object 40,.object self => Objects.get deny h self secret actual h.nodes.length
  | _,_ => none

def callSecret := SuperRef.call hooks 41 (constant (.object 41))
  (constant (str "method")) readSecret

structure Result (p : Program) : Prop where
  data : ClassDefinition.Defined ((wrapped p.events).allocate empty).2
    41 secret (.fresh (num p.secret)) (middle p)
  method : ClassDefinition.Defined ((middle p).allocate (fn 1 "method" 0)).2
    41 name (.fresh (.object 42)) (layered p)
  linked : SmSuperDispatch.Changed (layered p) 41 (some 39) (finalHeap p)
  outer : Finds (finalHeap p) 41 "method" 42 1
  receiver : preserves (finalHeap p) 41
  selects : SuperRef.resolve 41 (constant (.object 41)) (constant (str "method")) (finalHeap p) =
    some (.normal (SmSuperHome.raw 39 "method" (.object 41)),finalHeap p)
  inner : Get deny (finalHeap p) 39 name (.object 41) 1 (.normal (.object 40),finalHeap p)
  notForeign : Get deny (finalHeap p) 39 secret (.object 39) 2 (.normal .undef,finalHeap p)
  actual : Get deny (finalHeap p) 41 secret (.object 41) 1 (.normal (num p.secret),finalHeap p)
  value : callSecret (finalHeap p) = some (.normal (num p.secret),finalHeap p)

theorem result (p) : Result p :=
  ⟨ClassDefinition.install_iff.mp rfl,ClassDefinition.install_iff.mp rfl,
    SmSuperDispatch.update_iff.mp rfl,get_iff.mpr rfl,same_receiver _ _,rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

theorem matched (p) :
    HarnessSelf.equal (num p.secret) (num p.expected) = true ↔
    callSecret (finalHeap p) = some (.normal (num p.expected),finalHeap p) := by
  rw [HarnessSelf.same_iff,(result p).value]
  constructor
  · intro eq;rw [eq]
  · exact fun eq => Completion.normal.inj (Prod.mk.inj (Option.some.inj eq)).1

end JsProof.Test262.SmSuperProxyChain
