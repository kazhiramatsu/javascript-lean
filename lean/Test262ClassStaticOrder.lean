import Test262ClassStaticLocked

/-!
Object.getOwnPropertyNames snapshots ordinary keys without calling
getters. Both its returned array and the expected dense literal have
the same length and the same own element descriptors after construction.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassStatic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Properties (Fields Applies)
open Objects.Enumerate (create Created onlyNames element)

def factory : Arrays.Factory State where
  prototype := some ObjectBox.Brand.array.prototype
  brand id s := {s with arrays := id::s.arrays}

def names (o : Object) := o.ownKeys.filterMap onlyNames
def literals (xs : List Text) : List V := xs.map fun s => .primitive (.text s)

def compare (h : World) (id : ObjectId) (xs : List Text) : Option World := do
  let o ← h.node id
  let (_,t) ← create factory h (names o)
  let (_,w) ← create factory t (literals xs)
  guard (decide (names o = literals xs))
  return w

def Compared (h : World) (id : ObjectId) (xs : List Text) (w : World) : Prop :=
  ∃ o i t j, h.node id = some o ∧
    create factory h (names o) = some (i,t) ∧ create factory t (literals xs) = some (j,w) ∧
    names o = literals xs

variable {h t w : World} {id i j : ObjectId} {xs : List Text}

theorem compare_iff : compare h id xs = some w ↔ Compared h id xs w := by
  constructor
  · intro ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,left,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,right,ok⟩ := unpack ok
    obtain ⟨_,same,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,node,left,right,of_decide_eq_true (guarded same)⟩
  · rintro ⟨_,_,_,_,node,left,right,same⟩
    unfold compare
    exact repack node (repack left (repack right (repack (by rw [decide_eq_true same];rfl) rfl)))

def EqualArrays (w : World) (i j : ObjectId) : Prop :=
  i ≠ j ∧ ∃ a b, w.node i = some a ∧ w.node j = some b ∧
    Arrays.lengthOf a = Arrays.lengthOf b ∧
    ∀ n, n < Arrays.maxLength → a.own (Assign.indexKey n) = b.own (Assign.indexKey n)

theorem compare_arrays {vs : List V} (left : Created factory h vs i t)
    (right : Created factory t vs j w) : EqualArrays w i j := by
  obtain ⟨a,node,_,len,_⟩ := left.length
  obtain ⟨b,last,_,len',_⟩ := right.length
  refine ⟨?_,a,b,right.preserves node,last,len.trans len'.symm,?_⟩
  · intro eq
    cases eq
    cases node.symm.trans right.fresh
  · intro n small
    obtain ⟨a',node',x⟩ := left.index n small
    obtain ⟨b',last',y⟩ := right.index n small
    cases Option.some.inj (node.symm.trans node')
    cases Option.some.inj (last.symm.trans last')
    exact x.trans y.symm

theorem Compared.ordinary (ok : Compared h id xs w) (call : Objects.Calls State) :
    ∃ i t j o, h.node id = some o ∧
      Objects.Enumerate.run (Objects.Enumerate.ordinary factory call Assign.noBox) h .names (.object id) =
        some ⟨.normal i,t,[.effect (.keys id (.normal o.ownKeys)),.array (literals xs) i]⟩ ∧
      Created factory h (literals xs) i t ∧ Created factory t (literals xs) j w ∧ EqualArrays w i j := by
  obtain ⟨o,i,t,j,node,left,right,same⟩ := ok
  rw [same] at left
  have a := Objects.Enumerate.created left
  have b := Objects.Enumerate.created right
  refine ⟨i,t,j,o,node,?_,a,b,compare_arrays a b⟩
  rw [Objects.Enumerate.names node,Objects.Enumerate.observed]
  unfold names at same
  rw [same,left];rfl
end JsProof.Test262.ClassStatic
