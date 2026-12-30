import Test262PropertyHelper
import Test262GlobalVisibilityStart

/-!
ShadowRealm proposal, Stage 2.7, 10 February 2025, §§3.1.6, 3.2–3.4.
This ordinary heap projects only the tested global, intrinsic links and
properties. The host initializes the new realm successfully. No subclass
allocation, host hooks with visible actions or global overrides occur.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowBase
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

abbrev V := Objects.Value
abbrev Store := Heap (List ObjectId)

def str (s : String) : V := .primitive (.text (ascii s))
def num (n : Nat) : V := .primitive (.number (.ofNat n))
def tag : Key := .symbol 0

inductive Site where
  | global | ctor | proto | evaluate | importValue
  deriving DecidableEq, Repr, Lean.ToExpr

def Site.id : Site → ObjectId
  | .global => 2
  | .ctor => 3
  | .proto => 4
  | .evaluate => 5
  | .importValue => 6

def Site.callable : Site → Bool
  | .ctor | .evaluate | .importValue => true
  | _ => false

def Site.constructible : Site → Bool
  | .ctor => true
  | _ => false

def hidden (v : V) (w : Bool := true) := Descriptor.data v w false true

def entry (name : String) (v : V) (w : Bool := true) :=
  (varKey name,hidden v w)

def fn (name : String) (arity : Nat) (extras : List (Key × Descriptor) := []) : Object :=
  { prototype := some 1, properties :=
    [entry "length" (num arity) false,entry "name" (str name) false] ++ extras }

def realm : Store :=
  { extra := []
    nodes := [
      {}, {prototype := some 0},
      {prototype := some 0, properties := [entry "ShadowRealm" (.object Site.ctor.id)]},
      fn "ShadowRealm" 0 [(varKey "prototype",.data (.object Site.proto.id) false false false)],
      {prototype := some 0, properties := [
        entry "constructor" (.object Site.ctor.id),entry "evaluate" (.object Site.evaluate.id),
        entry "importValue" (.object Site.importValue.id),(tag,hidden (str "ShadowRealm") false)]},
      fn "evaluate" 1, fn "importValue" 2] }

def own (h : Store) (id : ObjectId) (k : Key) : Option Descriptor :=
  (h.node id).bind (·.own k)

def member (h : Store) (i : ObjectId) (key : Key) (v : V) :=
  ∀ call, Get call h i key (.object i) 1 (.normal v,h)

theorem direct {h : Store} {key : Key}
    (hit : own h i key = some (.data v w e c)) : member h i key v := by
  cases n : h.node i with
  | none => rw [own,n] at hit;cases hit
  | some o =>
    rw [own,n] at hit
    exact fun _ => ⟨_,.own n hit,.data⟩

theorem global_binding : member realm Site.global.id (varKey "ShadowRealm") (.object Site.ctor.id) :=
  direct (w:=true) (e:=false) (c:=true) rfl

theorem intrinsic : member realm Site.ctor.id (varKey "prototype") (.object Site.proto.id) :=
  direct (w:=false) (e:=false) (c:=false) rfl

theorem methods :
    member realm Site.proto.id (varKey "evaluate") (.object Site.evaluate.id) ∧
    member realm Site.proto.id (varKey "importValue") (.object Site.importValue.id) :=
  ⟨direct (w:=true) (e:=false) (c:=true) rfl,direct (w:=true) (e:=false) (c:=true) rfl⟩

def instanceNode : Object := {prototype := some Site.proto.id}

/-- Project the fresh realm record to its unique wrapper ID. The host
initializes a fresh ordinary global and returns to the same caller. -/
def construct (h : Store) : ObjectId × Store :=
  let (i,t) := h.allocate instanceNode
  (i,{t with extra := i :: h.extra})

def validate (h : Store) : V → Bool
  | .object i => h.extra.any (fun j => decide (i = j))
  | _ => false

structure Born (h : Store) (i : ObjectId) (t : Store) : Prop where
  allocation : construct h = (i,t)
  fresh : h.node i = none
  present : t.node i = some instanceNode
  preserve : ∀ j o, h.node j = some o → t.node j = some o
  slot : validate t (.object i) = true
  other : ∀ j, i ≠ j → validate t (.object j) = validate h (.object j)

theorem created (h : Store) : Born h (construct h).1 (construct h).2 := by
  refine ⟨rfl,h.allocate_fresh instanceNode,h.node_allocate instanceNode,fun _ _ hit => Heap.allocate_preserves hit instanceNode,?_,?_⟩
  · change (decide (h.nodes.length = h.nodes.length) || _) = true
    rw [decide_eq_true rfl];rfl
  · intro j ne
    change (decide (j = (construct h).1) || _) = _
    rw [decide_eq_false (Ne.symm ne)];rfl

theorem unique_pair (a : Born h i t) (b : Born t j u) :
    i ≠ j ∧ u.node i = some instanceNode ∧ validate u (.object i) = true := by
  have ne : i ≠ j := by
    intro eq
    subst j
    have conflict := a.present.symm.trans b.fresh
    cases conflict
  exact ⟨ne,b.preserve _ _ a.present,(b.other i (Ne.symm ne)).trans a.slot⟩

theorem prototype_unbranded : validate realm (.object Site.proto.id) = false := rfl

theorem inherits {h : Store} (born : Born realm i h) :
    (∃ o, h.node i = some o ∧ o.prototype = some Site.proto.id) ∧
    member h Site.ctor.id (varKey "prototype") (.object Site.proto.id) ∧
    validate h (.object Site.proto.id) = false := by
  obtain ⟨eq,_,_,_,_,_⟩ := born
  cases eq
  exact ⟨⟨_,rfl,rfl⟩,direct (w:=false) (e:=false) (c:=false) rfl,rfl⟩

end JsProof.Test262.ShadowBase
