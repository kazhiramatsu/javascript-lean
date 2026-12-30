import Test262SmClassDirectReturn

/-!
Select the real constructor, build the class/prototype pair, then define the ordinary static function on the constructor. A different declaration later preserves all old objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassDirect
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)

open SmSuperDispatch (number)

open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmSuperDispatch (Invoked)
open ClassDefinition (Parent)


-- IdentifierName and a non-computed string literal can identify the
-- constructor method. Computed, static, and ordinary methods cannot.
inductive Spelling where
  | identifier (name : String)
  | quoted (text : Text)
  | computed (text : Text)
  deriving Lean.ToExpr

def selects (isStatic : Bool) : Spelling → Bool
  | .computed _ => false
  | .identifier x => !isStatic && x == "constructor"
  | .quoted s => !isStatic && Values.Text.equal s (ascii "constructor")

theorem classification :
    selects false (.identifier "constructor") = true ∧
    selects false (.quoted (ascii "constructor")) = true ∧
    selects false (.computed (ascii "constructor")) = false ∧
    (∀ k, selects true k = false) :=
  ⟨rfl,rfl,rfl,fun k => by cases k <;> rfl⟩

-- Both methods in the pair have spelling constructor. The order of
-- the static and instance definitions determines the selected index.
def elements (r : Pair) := [r.staticFirst,!r.staticFirst]

def marked (staticFlag : Bool) := selects staticFlag (.identifier "constructor")

theorem distinguish (r : Pair) :
    (elements r).filter marked = [false] ∧ (elements r).filter (!marked ·) = [true] := by
  cases r with
  | mk name nul first => cases first <;> exact ⟨rfl,rfl⟩

def Pair.parent (r : Pair) : Parent := ⟨1,if r.parentNull then none else some 0⟩
def Pair.built (r : Pair) (h : Store) := TargetSuper.fresh r.parent r.name 0 h
def method := fn 1 "constructor" 0
def Pair.withMethod (r : Pair) (h : Store) := ((r.built h).allocate method).2
def Pair.function (r : Pair) (h : Store) := TargetSuper.constructor r.name 0 1 h.nodes.length
def Pair.install (r : Pair) (h : Store) :=
  (r.withMethod h).setNode (h.nodes.length+1)
    ((r.function h).put (key "constructor") (ClassDefinition.method (h.nodes.length+2)))

structure Installed (r : Pair) (h : Store) : Prop where
  selection : (elements r).filter marked = [false] ∧ (elements r).filter (!marked ·) = [true]
  heritage : r.parentNull = true →
    ClassDefinition.Selected ⟨1,fun _ => false,TargetSuper.inherited⟩ h (.primitive .null)
      (.normal r.parent,h)
  methodSlot : (r.install h).node (h.nodes.length + 2) = some method
  define : ClassDefinition.Defined (r.withMethod h) (h.nodes.length+1) (key "constructor")
    (ClassDefinition.method (h.nodes.length+2)) (r.install h)
  staticSlot : Get deny (r.install h) (h.nodes.length+1) (key "constructor")
    (.object (h.nodes.length+1)) 1 (.normal (.object (h.nodes.length+2)),r.install h)
  ownSlot : Get deny (r.install h) h.nodes.length (key "constructor") (.object h.nodes.length)
    1 (.normal (.object (h.nodes.length+1)),r.install h)
  base : (r.install h).node h.nodes.length =
    some (TargetSuper.proto r.parent.proto (h.nodes.length+1))
  keep : ∀ i o, h.node i = some o → (r.install h).node i = some o

theorem installed (r : Pair) (h : Store) : Installed r h := by
  obtain ⟨_,free,base,ctor,old⟩ := TargetSuper.materialized r.parent r.name 0 h
  have size : (r.built h).nodes.length = h.nodes.length + 2 := by
    unfold Pair.built TargetSuper.fresh Heap.allocate
    dsimp only
    rw [List.length_append,List.length_append]
    rfl
  have made : (r.withMethod h).node (h.nodes.length+2) = some method := by
    rw [← size]
    exact Heap.node_allocate _ _
  have slot : (r.withMethod h).node (h.nodes.length+1) = some (r.function h) :=
    Heap.allocate_preserves ctor _
  have did : ClassDefinition.Defined (r.withMethod h) (h.nodes.length+1) (key "constructor")
      (ClassDefinition.method (h.nodes.length+2)) (r.install h) := ClassDefinition.creates slot rfl rfl
  have preserved := did.effect.2.2
  have proto := (preserved _ (Nat.ne_of_lt (Nat.lt_succ_self h.nodes.length))).trans
    (Heap.allocate_preserves base method)
  refine ⟨distinguish r,?_,(preserved _ (Nat.ne_of_gt (Nat.lt_succ_self _))).trans made,
    did,did.get deny _ _,⟨_,.own proto rfl,.data⟩,proto,?_⟩
  · intro nul
    unfold Pair.parent
    rw [nul]
    rfl
  · intro i o node
    have diff : i ≠ h.nodes.length + 1 := by
      intro eq
      subst i
      cases node.symm.trans free
    exact (preserved i diff).trans (Heap.allocate_preserves (old _ _ node) _)

inductive Sequential : List Pair → Store → Store → Prop where
  | stop : Sequential [] h h
  | more : Installed r h → Sequential rs (r.install h) t → Sequential (r::rs) h t

theorem sequence (rs : List Pair) (h : Store) :
    ∃ t, Sequential rs h t ∧ ∀ i o, h.node i = some o → t.node i = some o := by
  induction rs generalizing h with
  | nil => exact ⟨_,.stop,fun _ _ known => known⟩
  | cons r rest ih =>
    obtain ⟨t,ran,keep⟩ := ih (r.install h)
    have ok := installed r h
    exact ⟨t,.more ok ran,fun i o node => keep _ _ (ok.keep i o node)⟩

end JsProof.Test262.SmClassDirect
