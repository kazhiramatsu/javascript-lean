import Test262EvalVisibilityExecute

/-!
ECMA-262 edition 16 §6.2.5.6 PutValue and assignment evaluation. The accepted strict callback must resolve a missing binding, evaluate its numeric RHS and throw a fresh error. An assignment resulting in a normal write is outside this asserted branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalVisibility
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)
open EvalCells (Store Heap Scope inside top nested enter localId localFrame outer evalId root
  FunctionBody readValue absent context gate destination owner instantiate writeVar)

def strictScope : Scope := [.frame EvalCells.callId,root]

/-- An unresolved assignment evaluates its numeric right operand first.
Strict PutValue raises ReferenceError without invoking GetValue on x. -/
def throwWrite (s : Store) (n : Nat) : Option (V × Heap) := do
  let (.normal none,h) ← Env.resolve (context "x" true) s.heap strictScope | none
  guard (EvalCells.sameHeap h s.heap)
  let rhs := num n
  let (.object i,t) := (context "x" true).referenceError h | none
  let (.normal ctor,w) ← Objects.get (context "x" true).calls t i (key "constructor")
    (.object i) t.nodes.length | none
  guard (ctor = .object EvalCells.ctor)
  guard (EvalCells.sameHeap w t)
  pure (rhs,t)

structure FailedWrite (s : Store) (n : Nat) (v : V) (h : Heap) : Prop where
  absent : Env.Resolves (context "x" true) s.heap strictScope (.normal none,s.heap)
  value : v = num n
  fresh : h = (EvalCells.reference s.heap).2
  exception : ∃ i, EvalCells.reference s.heap = (.object i,h) ∧
    Objects.Get (context "x" true).calls h i (key "constructor")
      (.object i) h.nodes.length (.normal (.object EvalCells.ctor),h)

theorem throwWrite_iff {s n v h} : throwWrite s n = some (v,h) ↔ FailedWrite s n v h := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,resolved,ok⟩ := unpack ok
    cases r with
    | normal o =>
      cases o with
      | none =>
        obtain ⟨_,same,rest⟩ := unpack ok
        have eq := EvalCells.same_iff.mp (allowed same)
        subst t
        obtain ⟨⟨c,k⟩,got,done⟩ := unpack rest
        cases c with
        | normal a =>
          obtain ⟨_,valid,done⟩ := unpack done
          obtain ⟨_,sameHeap,done⟩ := unpack done
          cases done
          cases allowed valid
          cases EvalCells.same_iff.mp (allowed sameHeap)
          exact ⟨Env.resolve_iff.mp resolved,rfl,rfl,_,rfl,Objects.get_iff.mpr got⟩
        | _ => cases done
      | some _ => cases ok
    | _ => cases ok
  · intro w
    obtain ⟨i,raised,get⟩ := w.exception
    cases raised
    rw [w.value]
    exact repack (Env.resolve_iff.mpr w.absent)
      (repack (permit (EvalCells.same_iff.mpr rfl)) (repack (Objects.get_iff.mp get)
        (repack (permit rfl) (repack (permit (EvalCells.same_iff.mpr rfl)) rfl))))

theorem FailedWrite.unchanged {s n v h} (ok : FailedWrite s n v h) :
    h.extra = s.memory ∧ ∀ i o, s.heap.node i = some o → h.node i = some o := by
  rw [ok.fresh]
  exact ⟨rfl,fun _ _ hit => Objects.Heap.allocate_preserves hit _⟩

end JsProof.Test262.EvalVisibility
