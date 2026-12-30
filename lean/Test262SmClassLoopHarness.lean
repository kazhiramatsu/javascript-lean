import Test262SmEvalSyntaxCaught

/-!
A separate projection for unmodified Test262 assert.throws. Allocate a fresh error, resolve constructor through the object's actual prototype and pass the same object into the shared catch handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIntrinsicError
open Objects
open TryCatch (World Action)
open GeneratorMeta (V key ascii)

inductive Kind where
  | reference | typeError | range | syntax
  deriving DecidableEq, Lean.ToExpr

def Kind.ctor : Kind → Nat
  | .reference => 10
  | .typeError => 14
  | .range => 8
  | .syntax => 12

def Kind.object (k : Kind) : Object := {prototype:=some (k.ctor+1)}

-- Preserve the complete original global and intrinsic projection.
def Ready (h : World) := ∀ i o, HarnessSelf.initial.node i = some o → h.node i = some o

theorem initial : Ready HarnessSelf.initial := fun _ _ hit => hit

def next (k : Kind) (h : World) := (h.allocate k.object).2
def raise (k : Kind) : Action := fun h => some (.thrown (.object h.nodes.length),next k h)

theorem Ready.after {h} (ok : Ready h) (k : Kind) : Ready (next k h) :=
  fun _ _ present => Heap.allocate_preserves (ok _ _ present) k.object

theorem prototype (k : Kind) :
    ∃ o, HarnessSelf.initial.node (k.ctor+1) = some o ∧
      o.own (key "constructor") = some (.fresh (.object k.ctor)) := by
  cases k <;> exact ⟨_,rfl,rfl⟩

def Constructor (k : Kind) (h t : World) :=
  Get TryCatch.calls t h.nodes.length (key "constructor") (.object h.nodes.length) 2
    (.normal (.object k.ctor),t)

theorem lookup {h} (ok : Ready h) (k : Kind) : Constructor k h (next k h) := by
  obtain ⟨o,cell,found⟩ := prototype k
  exact ⟨some ⟨k.ctor+1,.fresh (.object k.ctor)⟩,.parent (h.node_allocate k.object)
    rfl rfl (.own (ok.after k _ o cell) found),.data⟩

structure Checked (k : Kind) (h t : World) : Prop where
  fresh : h.node h.nodes.length = none
  added : t.node h.nodes.length = some k.object
  identity : Constructor k h t
  run : TryFlow.Execution .undef (raise k) (some (SmCaught.catchError k.ctor)) none h
    (.returned .undef,t)
  exactHeap : t = next k h

theorem Ready.checked {h} (ok : Ready h) (k : Kind) : Checked k h (next k h) := by
  have found := lookup ok k
  have success : SmCaught.catchError k.ctor (.object h.nodes.length) (next k h) =
      some (.returned .undef,next k h) := by
    simp only [SmCaught.catchError]
    rw [get_iff.mp found]
    cases k <;> rfl
  exact ⟨h.allocate_fresh k.object,h.node_allocate k.object,found,
    TryFlow.caught (x:=Objects.Value.object h.nodes.length) (t:=next k h) rfl success,rfl⟩

theorem Checked.effects {k h t} (ok : Checked k h t) :
    t.nodes.length = h.nodes.length+1 ∧ t.extra = h.extra ∧
      ∀ i o, h.node i = some o → t.node i = some o := by
  rw [ok.exactHeap]
  refine ⟨?_,rfl,fun _ _ hit => Heap.allocate_preserves hit k.object⟩
  rw [next,Heap.allocate]
  simp only [List.length_append,List.length_cons,List.length_nil]

end JsProof.Test262.SmIntrinsicError
