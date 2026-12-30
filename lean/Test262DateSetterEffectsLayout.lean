import Test262DateSetterEffectsCore

/-! A literal argument allocates its ordinary receiver first, then a
function expression and that function's prototype. No implicit method
executes while evaluating the remaining arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096

def receiver (f : ObjectId) :=
  ({prototype:=some table.realm.objectProto} : Object).put Conversion.valueOfKey
    (.fresh (.object f))

def closure (f : ObjectId) :=
  ({prototype:=some table.realm.functionProto} : Object).put (key "prototype")
    (.data (.object (f+1)) true false false)

def copy (f : ObjectId) :=
  ({prototype:=some table.realm.objectProto} : Object).put (key "constructor")
    (.data (.object f) true false true)

abbrev Scope := ObjectId → Option (ObjectId × Assignment)

def extend (env : Scope) (f i : ObjectId) (x : Assignment) : Scope :=
  fun j => if j = f then some (i,x) else env j

def Preserves (w : W) (env later : Scope) :=
  ∀ i o, w.heap.node i = some o → later i = env i

def Callback (w : W) (env : Scope) (i : ObjectId) (x : Assignment) :=
  ∃ f, w.heap.node i = some (receiver f) ∧ w.heap.node f = some (closure f) ∧
    w.heap.node (f+1) = some (copy f) ∧ i ≠ f ∧ env f = some (i,x)

structure Allocation (w : W) (env : Scope) (x : Assignment)
    (t : W) (next : Scope) (i : ObjectId) : Prop where
  fresh : w.heap.node i = none
  pair : ∃ f u v, u = w.push (receiver f) none ∧ u.heap.node f = none ∧
    v = u.push (closure f) none ∧ v.heap.node (f+1) = none ∧
    t = v.push (copy f) none ∧ next = extend env f i x
  callback : Callback t next i x
  retains : Preserves w env next
  heap : w.extendsHeap t

theorem allocate (w : W) (env : Scope) (x : Assignment) :
    ∃ t next i, Allocation w env x t next i := by
  let i := w.heap.nodes.length
  let f := i+1
  let u := w.push (receiver f) none
  let v := u.push (closure f) none
  let t := v.push (copy f) none
  have n : u.heap.nodes.length = f := by
    change (w.heap.nodes ++ [_]).length = _
    rw [List.length_append];rfl
  have p : v.heap.nodes.length = f+1 := by
    change (u.heap.nodes ++ [_]).length = _
    rw [List.length_append,n];rfl
  obtain ⟨fresh,obj,_,a⟩ := w.pushed (receiver f) none
  have two := u.pushed (closure f) none
  dsimp only at two
  rw [n] at two
  obtain ⟨newFn,funNode,_,b⟩ := two
  have three := v.pushed (copy f) none
  dsimp only at three
  rw [p] at three
  obtain ⟨newP,proto,_,c⟩ := three
  refine ⟨t,extend env f i x,i,fresh,⟨f,u,v,rfl,newFn,rfl,newP,rfl,rfl⟩,
    ⟨f,((World.append b c).2 _ _ obj).1,(c.2 _ _ funNode).1,proto,
      Nat.ne_of_lt (Nat.lt_succ_self i),?_⟩,?_,World.append a (World.append b c)⟩
  · rw [extend,ite_eq_left rfl]
  · intro j o old
    have ne : j ≠ f := by
      intro eq
      subst j
      have bad := (a.2 _ _ old).1
      change u.heap.node f = _ at bad
      rw [newFn] at bad;cases bad
    rw [extend,ite_eq_right ne]

end JsProof.Test262.DateSetterEffects
