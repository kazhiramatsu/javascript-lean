import Test262UsingEvalInner
import Test262UsingThrowTrial

/-!
The direct eval identifier resolves to the realm intrinsic. PerformEval reports an early SyntaxError, before EvalDeclarationInstantiation and before any source operation. The host permits string compilation in this profile. No arbitrary eval result is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingEval
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


open ResourceStack (Reads load load_iff)
open UsingOrder (hint)
open Negative.ResourceErrors (Claim)

def syntaxCtor : ObjectId := 23
def syntaxProto : ObjectId := 24
def evalId : ObjectId := 25

def realm (k : Family) : World :=
  let h := ResourceStack.initial k
  let g := ((ResourceStack.global k).put (key "eval") (ResourceStack.native evalId)).put
    (key "SyntaxError") (ResourceStack.native syntaxCtor)
  let t := h.setNode 2 g
  let d := t.extra.store
  { nodes := t.nodes ++ [ResourceStack.ctor syntaxProto,
      ResourceStack.prototypeOf syntaxCtor,ResourceStack.fn]
    extra := {t.extra with store:={d with functions:=syntaxCtor::evalId::d.functions}} }

structure Realm (k : Family) : Prop where
  direct : Reads k (realm k) 2 "eval" (.object evalId)
  invokes : ResourceStack.callable (realm k) evalId = true
  constructorRead : Reads k (realm k) 2 "SyntaxError" (.object syntaxCtor)
  template : Reads k (realm k) syntaxCtor "prototype" (.object syntaxProto)
  constructorSlot : Reads k (realm k) syntaxProto "constructor" (.object syntaxCtor)
  different : syntaxCtor ≠ 20 ∧ syntaxCtor ≠ 21 ∧ syntaxCtor ≠ evalId

theorem installed (k : Family) : Realm k := by
  cases k <;> exact ⟨load_iff.mp rfl,rfl,load_iff.mp rfl,load_iff.mp rfl,load_iff.mp rfl,
    by decide⟩

def failure (h : World) := ResourcePromise.makeError syntaxProto h

abbrev Response := Objects.Outcome (Resources.Slots ResourcePromise.Data) V

def perform (p : Program) (h : World) (enter : V → World → Option Response) :
    Option Response := do
  let _ ← project p
  let (e,t) := failure h
  Objects.Outcome.bind (.throwValue (.object e),t) enter

structure Early (p : Program) (h : World) : Prop where
  excluded : ∃ q, Forbidden p q
  stopped : ∀ enter, perform p h enter =
    some (.throwValue (.object (failure h).1),(failure h).2)
  identity : (failure h).1 = h.nodes.length
  fresh : h.node (failure h).1 = none
  brand : (failure h).2.extra.errorData (failure h).1 = true
  parent : (failure h).2.node (failure h).1 = some {prototype:=some syntaxProto}
  keeps : ∀ i o, h.node i = some o → (failure h).2.node i = some o
  jobs : (failure h).2.extra.store.jobs = h.extra.store.jobs

theorem early {p : Program} {q : Claim} (bad : project p = some q) (h : World) :
    Early p h := by
  exact ⟨⟨q,forbidden bad⟩,fun enter => by rw [perform,bad]; rfl,rfl,
    h.allocate_fresh {prototype:=some syntaxProto},ite_eq_left rfl,
    h.node_allocate {prototype:=some syntaxProto},fun _ _ hit =>
      Heap.allocate_preserves hit {prototype:=some syntaxProto},rfl⟩

end JsProof.Test262.UsingEval
