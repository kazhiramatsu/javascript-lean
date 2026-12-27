import Test262PrimitiveDescriptorSite

/-! Verify literal and separately asserted values against the same
object. A prior own-property test has to be true. The invocation of
verifyProperty is never skipped as a path to successful checking. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveDescriptor
open Objects PrimitiveSurface
open PrimitiveHome (key)

inductive Expected where
  | reference (x : Entry)
  | literal (t : Values.Text)
  deriving Repr, Lean.ToExpr

def Expected.check (s : Site) : Expected → Bool
  | .reference x => decide (x = s.path.owner) && Properties.same s.value (.object x.id)
  | .literal t => Properties.same s.value (.primitive (.text t))

def Expected.Holds (s : Site) : Expected → Prop
  | .reference x => Reads s.path.heap 0 (key x.name) s.value
  | .literal t => s.value = .primitive (.text t)

theorem expected {e : Expected} (ok : e.check s = true) : e.Holds s := by
  cases e with
  | reference x =>
    rw [Expected.check,Bool.and_eq_true,decide_eq_true_eq,Properties.same_iff] at ok
    rw [Expected.Holds,ok.2,ok.1]
    exact binding _
  | literal => exact (Properties.same_iff _ _).mp ok

def fromSet : Site := ⟨⟨.set,true⟩,.stringTag⟩

def Alias (s : Site) : Prop :=
  s = fromSet ∧
  ∃ id h, s.path.heap.allocate s.emptyReceiver = (id,h) ∧
    s.path.heap.node id = none ∧ h.node id = some s.emptyReceiver ∧
    s.emptyReceiver.prototype = some s.path.id ∧ h.node s.path.id = some s.path.node

theorem from_empty_set : Alias fromSet := by
  let s := fromSet
  let h := s.path.heap
  let o := s.emptyReceiver
  exact ⟨rfl,_,_,rfl,h.allocate_fresh o,h.node_allocate o,rfl,
    Heap.allocate_preserves (proto_node .set) o⟩

theorem guard_registered :
    Properties.Method.mk ["Object","prototype"] "hasOwnProperty" "hasOwnProperty" 1 ∈
      Properties.standard "Object" := by
  repeat first | exact .head _ | apply List.Mem.tail _

structure Program where
  site : Site
  first : Option Expected
  second : Option Expected
  descriptor : Option Expected
  writable : Bool
  enumerable : Bool
  configurable : Bool
  guarded : Bool
  aliasOfSet : Bool
  deriving Repr, Lean.ToExpr

def Program.values (p : Program) :=
  p.first.toList ++ p.second.toList ++ p.descriptor.toList

def check (p : Program) :=
  p.site.supported &&
  p.values.all (Expected.check p.site) &&
  decide (p.writable = p.site.field.writable ∧ p.enumerable = false ∧ p.configurable = true) &&
  (p.second.isNone || p.site.collection) &&
  (!p.guarded || decide (p.site = weakSite)) &&
  (!p.aliasOfSet || decide (p.site = fromSet))

structure Verified (p : Program) : Prop where
  source : Bound p.site.path
  symbol : Reads p.site.path.heap 0 (key "Symbol") (.object 8) ∧
    Reads p.site.path.heap 8 (key "toStringTag") (.symbol 0)
  own : p.site.path.node.own p.site.field.key =
    some (.data p.site.value p.writable p.enumerable p.configurable)
  read : Reads p.site.path.heap p.site.path.id p.site.field.key p.site.value
  fromAlias : p.aliasOfSet = true → Alias p.site
  claims : BigIntMethod.Visits (Expected.Holds p.site) p.values
  inheritedRead : p.second.isSome = true → Inherited p.site
  guardedBranch : p.guarded = true →
    p.site = weakSite ∧
    Properties.Method.mk ["Object","prototype"] "hasOwnProperty" "hasOwnProperty" 1 ∈
      Properties.standard "Object" ∧
    (∀ call : Calls Unit, Get call p.site.path.heap p.site.path.id (key "hasOwnProperty")
      (.object p.site.path.id) 2 (.normal (.object 15),p.site.path.heap)) ∧
    (p.site.path.node.own p.site.field.key).isSome = true
  probe : ∀ call : Calls Unit, ∃ after, Properties.Probed call p.site.path.heap p.site.path.id
    p.site.field.key p.site.value trial p.writable after

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  dsimp only [check] at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨valid,values⟩,w,e,c⟩,more⟩,guarded⟩,aliasValid⟩ := ok
  refine ⟨supported_bound valid,shared_tag _,?_,current_value valid,?_,
    BigIntMethod.all (fun _ => expected) values,?_,?_,?_⟩
  · rw [w,e,c]; exact supported_own valid
  · intro yes
    cases aliasValid with
    | inl no => rw [yes] at no;cases no
    | inr same => rw [same];exact from_empty_set
  · intro yes
    cases more with
    | inl no =>
      cases x : p.second with
      | none => rw [x] at yes;cases yes
      | some => rw [x] at no;cases no
    | inr can => exact inherited valid can
  · intro yes
    cases guarded with
    | inl no => rw [yes] at no;cases no
    | inr same => rw [same]; exact ⟨rfl,guard_registered,guard_read,guard_taken⟩
  · rw [w];exact probes valid

end JsProof.Test262.PrimitiveDescriptor
