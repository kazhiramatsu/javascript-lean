import JStatic
import JProofFields
import JProofControl
import JTBridge
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def Clean (s : Ty) := {x : E s // x.val.ok = true}

def accept {s : Ty} (x : E s) : Option (Clean s) :=
  if h : x.val.ok = true then some ⟨x,h⟩ else none

theorem accept_iff {s : Ty} (x : E s) : (accept x).isSome = true ↔ Safe x := by
  cases he : x.val.ok <;> simp [accept,Safe,x.property,he]
  rfl

theorem success_unique {s : Ty} {x : E s} (h : Safe x) :
    ∃ y : Clean s, (accept x = some y ∧ y.val.val = x.val ∧ Has s y.val.val) ∧ ∀ z, accept x = some z → z = y := by
  refine ⟨⟨x,h.2⟩, ⟨by simp [accept,h.2],rfl,h.1⟩, ?_⟩
  intro y hy
  simp [accept,h.2] at hy
  exact (Option.some.inj hy).symm

theorem total_int : op {} "int" [] = atom "int" := by
  have h := r299
  unfold route at h
  simp [op,h,atom]
theorem total_value : op {} "value" [] = atom "value" := by
  have h := r1014
  unfold route at h
  simp [op,h,atom]
theorem total_nil_explicit (token : T) (h : token.ok = true) :
    op {} "@nil" [token] = nilV ∧ (op {} "@nil" [token]).ok = true := by
  have r := r52
  unfold route at r
  have e : op {} "@nil" [token] = nilV := by
    simp [op,h,r]
    <;> rfl
  exact ⟨e, e.symm ▸ goodAtom "list"⟩
theorem total_abnormal (r : Ty) (token : T) (ht : token.ok = true)
    (o : E .t_out) (h : o.val.ok = true) :
    op {} "@specret_out" [token,o.val] = (abnormal r o).val ∧ Safe (abnormal r o) := by
  have e := r53
  unfold route at e
  constructor
  · simp [op,e,h,ht]
    <;> rfl
  · apply safe
    change (T.node "specret_out" [o.val]).ok = true
    simp [T.ok,h]
theorem total_asType (x t : T) (hx : x.ok = true) (ht : t.ok = true) :
    (op {} "asType" [x,t]).ok = true := by
  apply calcOp (k:="asType") (xs:=[x,t]) r86 (by simp [hx,ht])
  change (if t.tag == "value" then asVal x else x).ok = true
  split
  · exact goodAs hx
  · exact hx

theorem parseAny (cfg : Input) (s b p : T) (hs : s.ok = true) (hb : b.ok = true) (hp : p.ok = true) :
    op cfg "parse" [s,b,p] = flag (parseEntry cfg s b == some (some p)) := by
  have e := r381
  unfold route at e
  simp [op,e,hs,hb,hp]
  <;> rfl

-- The original type of accessor arguments includes noncallable primitives.
theorem invalidAccessor :
    ∃ (x : E .t_value) (b : E .t_bool), Safe x ∧ Safe b ∧
      (F.attributes_accessor_intro_4 x x b b).val = .fault "attributes_accessor_intro" := by
  let b := F.true_0
  let x := F.value_prim_1 (F.prim_bool_1 b)
  have hb : Safe b := total_true_0
  have hx : Safe x := total_value_prim_1 _ (total_prim_bool_1 _ hb.2).2
  refine ⟨x,b,hx,hb,?_⟩
  have e := r88
  unfold route at e
  change op {} "attributes_accessor_intro" [x.val,x.val,b.val,b.val] = _
  simp only [op,List.all_cons,List.all_nil,hx.2,hb.2,Bool.and_true,List.length_cons,List.length_nil]
  have he : x.val = yes := by
    change op {} "value_prim" [op {} "prim_bool" [op {} "true" []]] = _
    have a : op {} "true" [] = yes := by rfl
    have c : op {} "prim_bool" [yes] = yes := by
      simp only [op,T.ok,yes,flag,List.all_cons,List.all_nil,Bool.and_true]
      <;> rfl
    rw [a,c]
    simp only [op,T.ok,yes,flag,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  rw [he]
  simp [e]
  <;> rfl
def AccessorArg := {x : Clean .t_value // ∃ a, x.val.val.acc? = some a}
def makeAccessor (g s : AccessorArg) (e c : Clean .t_bool) : Clean .t_attributes_accessor :=
  ⟨F.attributes_accessor_intro_4 g.val.val s.val.val e.val c.val, by
    obtain ⟨i,hi⟩ := g.property
    obtain ⟨j,hj⟩ := s.property
    exact (total_attributes_accessor_intro_4 _ _ _ _ g.val.property s.val.property
      e.property c.property i j hi hj).2⟩
end JsProof.JSCert.Typed.Total
