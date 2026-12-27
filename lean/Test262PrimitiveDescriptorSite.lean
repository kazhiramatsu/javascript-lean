import Test262PrimitiveLinks

/-! The initial descriptor comes from the intrinsic holder. Ordinary
operations apply to these keys, including Array.prototype.constructor
which dispatches to an ordinary non-index definition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace JsProof.Test262.PrimitiveSurface
open Objects
open PrimitiveHome (key tagKey)

inductive Field where
  | constructorName | stringTag
  deriving Repr, Lean.ToExpr, DecidableEq

def Field.key : Field → Key
  | .constructorName => PrimitiveHome.key "constructor"
  | .stringTag => tagKey

def Field.writable : Field → Bool
  | .constructorName => true
  | .stringTag => false

def Field.value (x : Entry) : Field → Objects.Value
  | .constructorName => .object x.id
  | .stringTag => tag x

theorem ordinary (f : Field) :
    f.key ≠ Assign.lengthKey ∧ f.key.arrayIndex = none ∧
    ∀ o n w d, Arrays.defineSlot o n w f.key d = some (o.put f.key d) := by
  cases f <;> exact ⟨by decide,rfl,fun _ _ _ _ => rfl⟩

structure Site where
  path : Path
  field : Field
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.supported (s : Site) :=
  s.path.valid && match s.field with
  | .constructorName => s.path.instanceSide && s.path.owner != .iterator
  | .stringTag => s.path.owner.tagged && s.path.instanceSide != s.path.owner.singleton

def Site.value (s : Site) := s.field.value s.path.owner

theorem supported_own {s : Site} (ok : s.supported = true) :
    s.path.node.own s.field.key = some (.data s.value s.field.writable false true) := by
  obtain ⟨⟨x,side⟩,field⟩ := s
  cases side <;> cases field <;> cases x <;> first | rfl | cases ok

theorem supported_bound {s : Site} (ok : s.supported = true) : Bound s.path :=
  bound (Bool.and_eq_true_iff.mp ok).1

theorem current_value {s : Site} (ok : s.supported = true) :
    Reads s.path.heap s.path.id s.field.key s.value :=
  reads (supported_bound ok).node (supported_own ok)

def trial := Objects.Value.primitive (.text (Assignments.ascii "unlikelyValue"))

theorem different (s : Site) : s.value ≠ trial := by
  obtain ⟨⟨x,side⟩,field⟩ := s
  cases field with
  | constructorName => intro eq;cases eq
  | stringTag => change tag x ≠ trial;cases x <;> decide

theorem probes {s : Site} (ok : s.supported = true) (call : Calls Unit) :
    ∃ after, Properties.Probed call s.path.heap s.path.id s.field.key
      s.value trial s.field.writable after :=
  Properties.probed call (supported_bound ok).node (supported_own ok) (different s)

def weakSite : Site := ⟨⟨.weakRef,true⟩,.constructorName⟩

theorem guard_read :
    ∀ call : Calls Unit, Get call weakSite.path.heap weakSite.path.id (key "hasOwnProperty")
      (.object weakSite.path.id) 2 (.normal (.object 15),weakSite.path.heap) := by
  intro call
  exact ⟨some ⟨3,link 15⟩,.parent (o:=instanceSide .weakRef) (j:=3) rfl rfl rfl
    (.own (o:=objectPrototype) (d:=link 15) rfl rfl),.data⟩

theorem guard_taken :
    (weakSite.path.node.own weakSite.field.key).isSome = true := rfl

-- A fresh Map or WeakMap with no iterable has no own constructor.
-- No code in this grammar observes the empty collection's private data.
def Site.emptyReceiver (s : Site) : Object := {prototype := some s.path.id}

def Site.collection (s : Site) : Bool :=
  s.path.instanceSide && s.field == .constructorName &&
    (decide (s.path.owner = .map) || decide (s.path.owner = .weakMap))

def Inherited (s : Site) : Prop :=
  (s.path.owner = .map ∨ s.path.owner = .weakMap) ∧
  ∃ id next, s.path.heap.allocate s.emptyReceiver = (id,next) ∧ s.path.heap.node id = none ∧
    (∀ call : Calls Unit, Get call next id s.field.key (.object id) 2 (.normal s.value,next))

theorem inherited {s : Site} (ok : s.supported = true) (fresh : s.collection = true) :
    Inherited s := by
  have cases_ok : s.path.owner = .map ∨ s.path.owner = .weakMap := by
    rw [Site.collection,Bool.and_eq_true,Bool.or_eq_true] at fresh
    rcases fresh.2 with first | second
    · exact .inl (of_decide_eq_true first)
    · exact .inr (of_decide_eq_true second)
  refine ⟨cases_ok,_,_,rfl,s.path.heap.allocate_fresh s.emptyReceiver,?_⟩
  have saved := Heap.allocate_preserves (supported_bound ok).node s.emptyReceiver
  intro call
  exact ⟨_,.parent (s.path.heap.node_allocate s.emptyReceiver) rfl rfl
    (.own saved (supported_own ok)),.data⟩

end JsProof.Test262.PrimitiveSurface
