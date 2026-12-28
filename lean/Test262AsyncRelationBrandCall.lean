import Test262AsyncRelationBrandRead
import Test262AsyncPrivateCallResult
import Test262AsyncEdgeQueue

/-!
The public method lookup and argument evaluation take place before suspension. The private name is resolved after the await continuation receives the same object. Promise identities and object identities occupy distinct spaces. A successful missing-then lookup covers only the pristine ordinary prototype chains created by this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRelationBrand
open Objects (Key ObjectId Search search search_iff)
open Classes (Store)
open AsyncPrivateCall (Ledger Role Task Stage undef complete finish)

def source (instanceOfC : Bool) : RelationBrand.Source :=
  if instanceOfC then .instance "C" else .literal false

def thenKey : Key := .string [116,104,101,110]

structure Scope where
  heap : Store
  owner : ObjectId

def method (s : Scope) : Option ObjectId := do
  let fn ← Classes.publicMethod s.heap s.owner "isNameIn"
  let owner ← RelationBrand.owner s.heap fn false
  guard (s.owner = owner)
  pure fn

def prepare (s : Scope) (which : Bool) : Option (ObjectId × Scope) := do
  let _ ← method s
  let (i,h) ← RelationBrand.make s.heap (source which)
  let .none ← search h i thenKey h.nodes.length | none
  pure (i,⟨h,s.owner⟩)

def Ready (s : Scope) (which : Bool) (i : ObjectId) (t : Scope) : Prop :=
  (∃ fn, method s = some fn) ∧ RelationBrand.Made s.heap (source which) i t.heap ∧
    Search t.heap i thenKey t.heap.nodes.length none ∧ t.owner = s.owner

theorem prepare_iff {s which i t} : prepare s which = some (i,t) ↔ Ready s which i t := by
  constructor
  · intro ok
    obtain ⟨fn,m,ok⟩ := AsyncEdge.bind_some ok
    obtain ⟨⟨j,h⟩,made,ok⟩ := AsyncEdge.bind_some ok
    obtain ⟨key,absent,ok⟩ := AsyncEdge.bind_some ok
    cases key <;> cases ok
    exact ⟨⟨fn,m⟩,RelationBrand.make_iff.mp made,search_iff.mpr absent,rfl⟩
  · obtain ⟨h,o⟩ := t
    rintro ⟨⟨fn,m⟩,made,absent,rfl⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨fn,m,Objects.Assign.bind_some_iff.mpr
      ⟨_,RelationBrand.make_iff.mpr made,Objects.Assign.bind_some_iff.mpr ⟨_,absent.run,rfl⟩⟩⟩

def gate (s : Scope) : RelationBrand.Gate := .hidden .field [RelationBrand.frame .field s.owner]

def resume (s : Scope) (i : ObjectId) : Option Bool := RelationBrand.membership s.heap i (gate s)

theorem resumed {s i b} : resume s i = some b ↔
    ∃ name, Classes.PrivateScope.Resolves "field" [RelationBrand.frame .field s.owner] name ∧
      b = (Classes.findSlot s.heap ⟨i,name.owner,"field"⟩).isSome :=
  RelationBrand.membership_iff

def start (who : Role) (i : ObjectId) (s : Ledger) : Option Ledger := do
  let t ← complete s.alloc.alloc (s.fresh + 1) (.fulfilled (.object i))
  t.subscribe (s.fresh + 1) (.unwrap who s.fresh)

theorem started (who : Role) (i : ObjectId) (s : Ledger) :
    ∃ t, start who i s = some t ∧
      t.lookup s.fresh = some (.pending []) ∧
      t.lookup (s.fresh+1) = some (.settled (.fulfilled (.object i))) ∧
      t.queue = s.queue ++ [(.unwrap who s.fresh,.fulfilled (.object i))] ∧
      t.fresh = s.fresh + 2 ∧ Async.Local s t := by
  let r := Async.Outcome.fulfilled (.object i)
  let u := s.alloc.alloc
  let v := u.notify (s.fresh + 1) [] r
  have pending : u.lookup (s.fresh + 1) = some (.pending []) := s.alloc.allocated
  have done : u.settle (s.fresh + 1) r = some v :=
    Async.State.settle_pending pending _ rfl
  have settled : v.lookup (s.fresh + 1) = some (.settled r) := u.put_here _ _
  have sub := Async.State.subscribe_settled settled (.unwrap who s.fresh)
  refine ⟨_,?_,?_,?_,?_,?_,(Async.Local.alloc s).trans ((Async.Local.alloc s.alloc).trans
    ((Async.Local.settle done).trans (Async.Local.subscribe sub)))⟩
  · have ok : complete u (s.fresh + 1) r = some v := by
      unfold complete
      rw [pending]
      exact done
    exact Objects.Assign.bind_some_iff.mpr ⟨v,ok,sub⟩
  · change v.lookup s.fresh = _
    rw [Async.State.notify_preserves _ _ _ _ _ (Nat.succ_ne_self _)]
    exact (s.alloc.alloc_preserves _ (Nat.lt_succ_self _)).trans s.allocated
  · exact settled
  · change (s.queue ++ []) ++ _ = _
    rw [List.append_nil]
  · rfl

end JsProof.Test262.AsyncRelationBrand
