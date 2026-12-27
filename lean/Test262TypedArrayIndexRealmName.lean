import Test262TypedArrayConstructorRead
import Test262TypedArrayWriteSet
import Test262TypedArrayWriteDefine
import Test262TypedArrayDelete

/-! The host adds one new intrinsic environment. Both environments
have the same set of concrete constructor names but distinct object
identities. Resolve the foreign constructor through the caller's own
name descriptor. The descriptor and intrinsic projections use the
existing ordinary Get relation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndexRealm
open Objects TypedArrays TypedArrayFamily TypedArrayBrands

inductive Site where
  | caller | other
  deriving DecidableEq, Repr, Lean.ToExpr

structure Identity where
  site : Site
  id : ObjectId
  deriving DecidableEq, Repr

def ctor (r : Site) (k : Element) : Identity := ⟨r,address .constructor k⟩

def name (k : Element) : Prop :=
  let h := projection k .constructor (.named "name")
  let key := TypedArrayProperties.propertyKey (.named "name")
  ∀ call : Calls Unit,
    Get call h (ctor .caller k).id key (.object (ctor .caller k).id) 1
      (.normal (string k.name),h)

theorem read_name (k : Element) : name k := by
  intro call
  refine ⟨_,.own (holder_node _ _ _) ?_,.data (w:=false) (e:=false) (c:=true)⟩
  rw [own_key];rfl

def field (key : String) : Option Descriptor := do
  let k ← TypedArrayConstructors.concrete key
  return .data (.object (ctor .other k).id) true false true

def global (key : String) : Heap Unit :=
  let o := project {} (.string (Assignments.ascii key)) (field key)
  ⟨[o],()⟩

def lookup (k : Element) : Prop :=
  let h := global k.name
  ∀ call : Calls Unit, Get call h 0 (.string (Assignments.ascii k.name)) (.object 0) 1
    (.normal (.object (ctor .other k).id),h)

theorem lookup_exact (k : Element) : lookup k := by
  intro call
  refine ⟨_,.own (o := project {} (.string (Assignments.ascii k.name)) (field k.name)) rfl ?_,
    .data (w:=true) (e:=false) (c:=true)⟩
  rw [field,TypedArrayConstructors.concrete_exact]
  exact Object.own_put _ _ _

structure Bound (k : Element) : Prop where
  source : name k
  target : lookup k
  usable : (Node.concrete k).constructible = true
  distinct : ctor .caller k ≠ ctor .other k
  backing : Identity.mk .other TypedArrayStates.bufferId ≠
    Identity.mk .caller TypedArrayStates.bufferId

theorem bound (k : Element) : Bound k :=
  ⟨read_name k,lookup_exact k,rfl,(fun eq => by cases eq),(fun eq => by cases eq)⟩

end JsProof.Test262.TypedArrayIndexRealm
