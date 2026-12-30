import Test262AnnexAliasModel

/-! Read the two references in the same realm, preserving the heap.
All three property reads resolve to own data for any external getter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.AnnexAlias
open Objects
open JsProof.Test262.Properties

def OwnRead (calls : Calls Unit) (h : Heap Unit) (id : ObjectId)
    (word : String) (x : Objects.Value) : Prop :=
  Get calls h id (ascii word) (.object id) 1 (.normal x,h)

structure Resolved (calls : Calls Unit) (h : Heap Unit)
    (r : Reference) (x : Objects.Value) : Prop where
  root : OwnRead calls h 0 r.fn.root (.object r.fn.constructorId)
  prototype : OwnRead calls h r.fn.constructorId "prototype" (.object r.fn.prototypeId)
  member : OwnRead calls h r.fn.prototypeId r.key x

theorem resolved (calls : Calls Unit) (r : Reference) (separate : Bool) :
    Resolved calls (initial separate) r (.object (r.location separate)) := by
  obtain ⟨i,k⟩ := r
  cases i <;> cases k <;> constructor <;> exact get_iff.mpr rfl

theorem initial_value (i : Original) (calls : Calls Unit) :
    Resolved calls (initial false) ⟨i,true⟩ (.object i.slot) ∧
    Resolved calls (initial false) ⟨i,false⟩ (.object i.slot) :=
  ⟨resolved calls ⟨i,true⟩ false,resolved calls ⟨i,false⟩ false⟩

theorem distinct_objects (i : Original) (calls : Calls Unit) :
    Resolved calls (initial true) ⟨i,true⟩ (.object (i.slot + 3)) ∧
    Resolved calls (initial true) ⟨i,false⟩ (.object i.slot) ∧
    OwnRead calls (initial true) (i.slot + 3) "name"
      (.primitive (.text ((bytes i.canonical).map Char.toNat))) ∧
    OwnRead calls (initial true) i.slot "name"
      (.primitive (.text ((bytes i.canonical).map Char.toNat))) ∧
    OwnRead calls (initial true) (i.slot + 3) "length" (.primitive (.number (.ofNat 0))) ∧
    OwnRead calls (initial true) i.slot "length" (.primitive (.number (.ofNat 0))) ∧
    Identity.same (.object (i.slot + 3)) (.object i.slot) = false := by
  refine ⟨resolved calls ⟨i,true⟩ true,resolved calls ⟨i,false⟩ true,?_,?_,?_,?_,?_⟩
  all_goals cases i <;> first | exact get_iff.mpr rfl | rfl

structure Program where
  left : Reference
  right : Reference
  deriving Lean.ToExpr

def check (p : Program) :=
  Identity.same (.object (p.left.location false)) (.object (p.right.location false))

def Verified (p : Program) : Prop :=
  ∀ calls : Calls Unit, ∃ x y, Resolved calls (initial false) p.left x ∧
    Resolved calls (initial false) p.right y ∧ Identity.same x y = true

theorem verified {p : Program} (ok : check p = true) : Verified p :=
  fun calls => ⟨_,_,resolved calls p.left false,resolved calls p.right false,ok⟩

theorem resolved_value {r : Reference} {x : Objects.Value} {calls : Calls Unit}
    (ok : Resolved calls (initial false) r x) : x = .object (r.location false) := by
  have h := (get_iff.mp ok.member).symm.trans (get_iff.mp (resolved calls r false).member)
  exact Completion.normal.inj (Prod.mk.inj (Option.some.inj h)).1

theorem check_iff (p : Program) : check p = true ↔ Verified p := by
  refine ⟨verified,?_⟩
  intro ok
  obtain ⟨x,y,u,v,w⟩ := ok (fun _ _ _ h => (.normal .undef,h))
  rw [resolved_value u,resolved_value v] at w
  exact w

theorem same_original (p : Program) : check p = true ↔ p.left.fn = p.right.fn := by
  obtain ⟨⟨a,ka⟩,⟨b,kb⟩⟩ := p
  cases a <;> cases b <;> change Identity.same (.object _) (.object _) = true ↔ _ = _
  all_goals rw [Identity.same_iff,Objects.Value.object.injEq]
  all_goals constructor <;> intro eq <;> first | rfl | cases eq

end JsProof.Test262.AnnexAlias
