import Test262SmSuperProxyChainLocal
import Test262SmSuperProxyChainForeignRead

/-!
Use one disjoint block of identities for the second realm. Both foreign scripts are indirect evaluations, even from strict callers, on the same foreign global. Their method bodies are tied to separately parsed source.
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
def realm2 (p : Claims) :=
  stack (localHeap p)
    [root 32 34,fn 30 "" 0 [hidden "constructor" (.object 33) true],
      fn 31 "Object" 1 [link 30 false],fn 31 "Function" 1 [link 31 false],
      fn 31 "hasOwnProperty" 1,fn 31 "eval" 1,
      {prototype:=some 30,properties:=[hidden "eval" (.object 35) true]}]

def literal (parent f : Nat) :=
  (SmSuperDelete.receiver parent).put name (.fresh (.object f))
def create (h : Store) := stack h [literal 30 (h.nodes.length+1),fn 31 "method" 0]
def owned (p) := create (realm2 p)
def wrapped (p) := create (owned p)

def engine : EvalResult.Engine Task Store where
  parse source := (decode source).map fun task => .body false task
  eval direct strict _ h := do
    guard (!direct && !strict)
    pure (.normal (.object h.nodes.length),create h)

structure Evaluated (h : Store) (s : Text) (task : Task) : Prop where
  global : Get deny h 36 (key "eval") (.object 36) 1 (.normal (.object 35),h)
  separate : h.node 0 = some (root 2 4) ∧ h.node 30 = some (root 32 34)
  localFn : h.node 4 = some (fn 1 "hasOwnProperty" 1)
  foreignFn : h.node 34 = some (fn 31 "hasOwnProperty" 1)
  indirect : ∀ caller, (EvalResult.Site.mk caller false).strict false = false
  parsed : Parsed s task
  done : ∀ caller, EvalResult.Performs engine true ⟨caller,false⟩ (text s) h
    (.normal (.object h.nodes.length)) (create h)
  disabled : ∀ caller, EvalResult.perform engine false ⟨caller,false⟩ (text s) h = none
  fresh : h.node h.nodes.length = none
  installs : ClassDefinition.Defined
    (((h.allocate (SmSuperDelete.receiver 30)).2.allocate (fn 31 "method" 0)).2)
    h.nodes.length name (.fresh (.object (h.nodes.length+1))) (create h)

theorem evaluated {h : Store} {s task} (ok : Parsed s task)
    (global : Get deny h 36 (key "eval") (.object 36) 1 (.normal (.object 35),h))
    (home : h.node 0 = some (root 2 4)) (far : h.node 30 = some (root 32 34))
    (localFn : h.node 4 = some (fn 1 "hasOwnProperty" 1))
    (foreignFn : h.node 34 = some (fn 31 "hasOwnProperty" 1)) :
    Evaluated h s task := by
  have decoded : engine.parse s = some (.body false task) := by
    change (decode s).map _ = _
    rw [decode_iff.mpr ok];rfl
  refine ⟨global,⟨home,far⟩,localFn,foreignFn,fun _ => rfl,ok,fun _ =>
    .complete (text:=s) (c:=.normal (.object h.nodes.length)) rfl rfl decoded rfl,
    fun _ => rfl,h.allocate_fresh (SmSuperDelete.receiver 30),?_⟩
  have eq : ((((h.allocate (SmSuperDelete.receiver 30)).2.allocate (fn 31 "method" 0)).2).setNode
      h.nodes.length (literal 30 (h.nodes.length+1))) = create h := by
    unfold Heap.allocate Heap.setNode create stack
    rw [List.append_assoc,List.set_append_right _ _ (Nat.le_refl h.nodes.length),Nat.sub_self]
    rfl
  rw [← eq]
  exact ClassDefinition.creates (Heap.allocate_preserves (h.node_allocate _) _) rfl rfl

structure Imported (p : Program) : Prop where
  foreign : Evaluated (realm2 p.events) p.first .own
  direct : Finds (owned p.events) 37 "method" 38 1
  receiver : preserves (owned p.events) 37
  home : SmSuperHome.Dispatch (owned p.events) 37 30 "hasOwnProperty" 34 (.object 37)
  result : runOwn 37 37 34 (owned p.events) = some (.normal (flag true),owned p.events)
  next : Evaluated (owned p.events) p.second .inherited
  distinct : (37 : Nat) ≠ 39
  retained : Finds (wrapped p.events) 37 "method" 38 1

theorem imported_ok {p} (a : Parsed p.first .own) (b : Parsed p.second .inherited) : Imported p :=
  ⟨evaluated a (get_iff.mpr rfl) rfl rfl rfl rfl,get_iff.mpr rfl,same_receiver _ _,
    dispatch (o:=literal 30 38) (a:=root 32 34) rfl rfl rfl rfl _,rfl,
    evaluated b (get_iff.mpr rfl) rfl rfl rfl rfl,by decide,get_iff.mpr rfl⟩

end JsProof.Test262.SmSuperProxyChain
