import Test262FreshSealInit

/-! A generated receiver is an interface between constructor rules
and integrity methods. The ordinary case is universal in all own
properties, including non-enumerable and implementation-defined ones.
Private slot effects are carried in the heap payload and framed by
the proof. Existence uses a minimal layout, not a claim that all
constructors produce empty ordinary descriptors. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FreshSeal
open Objects Objects.Integrity Objects.Integrity.Fresh

inductive Fits {S : Type} :
    Product → Ops S → Heap S → ObjectId → ObjectId → Object → Prop where
  | plain : h.node i = some o → o.Unique → Fits (.ordinary state) ordinary h i i o
  | indexed : h.node i = some o → o.properties = [] → b ≠ i → h.node b = some buffer →
      Fits (.indexed e) (Fresh.indexed (zeroView i b e) true false) h i i o
  | proxy : h.node target = some o → o.properties = [] → target ≠ i →
      forwards hooks h i target handler .preventExtensions →
      forwards hooks (h.setNode target (close o)) i target handler .keys →
      Fits .forward (Proxy.ops hooks) h i target o

def Layout {S : Type} (p : Product) (ops : Ops (Product × S)) (h : Heap (Product × S))
    (i target : ObjectId) (o : Object) :=
  h.extra.1 = p ∧ Fits p ops h i target o

theorem preserves {S : Type} {p : Product} {ops : Ops (Product × S)} {h : Heap (Product × S)}
    {i target : ObjectId} {o : Object} (ok : Layout p ops h i target o) :
    Seals ops h i target o ∧ (post h target o).extra.1 = p ∧ (post h target o).extra.2 = h.extra.2 := by
  refine ⟨?_,ok.1,rfl⟩
  cases ok.2 with
  | plain slot unique => exact on_ordinary slot unique
  | indexed slot empty _ _ => exact on_zero slot empty _ _
  | proxy slot empty _ first second => exact on_forward _ slot empty first second

def Witnessed (p : Product) :=
  ∃ (ops : Ops (Product × Unit)), ∃ h i target o, Layout p ops h i target o

theorem witnessed (p : Product) : Witnessed p := by
  cases p with
  | ordinary state =>
    exact ⟨ordinary,⟨[{}],(.ordinary state,())⟩,0,0,{},rfl,.plain rfl .nil⟩
  | indexed e =>
    exact ⟨Fresh.indexed (zeroView 1 0 e) true false,⟨[{},{}],(.indexed e,())⟩,1,1,{},rfl,
      .indexed (b := 0) (buffer := {}) rfl rfl (by decide) rfl⟩
  | forward =>
    exact ⟨Proxy.ops (forwarding 3 1 2),freshProxy (.forward,()),3,1,literal,rfl,
      .proxy (handler := 2) rfl rfl (by decide) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩⟩

def Successful (p : Product) : Prop :=
  Witnessed p ∧ ∀ {S : Type} {ops : Ops (Product × S)} {h : Heap (Product × S)}
    {i target o}, Layout p ops h i target o → Seals ops h i target o

theorem successful (p : Product) : Successful p :=
  ⟨witnessed p,fun ok => (preserves ok).1⟩

def Verified (dynamicProfile : Bool) (c : Invocation) : Prop :=
  c.code = dynamicProfile ∧ ∃ p, Creates dynamicProfile c p ∧ Successful p

def check (dynamicProfile : Bool) (c : Invocation) :=
  decide (c.code = dynamicProfile) && c.small

theorem check_iff {dynamicProfile : Bool} {c : Invocation} :
    check dynamicProfile c = true ↔ Verified dynamicProfile c := by
  rw [check,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨scope,size⟩
    obtain ⟨p,created⟩ := (creates_iff (allow := dynamicProfile)).mpr
      ⟨size,fun code => scope.symm.trans code⟩
    exact ⟨scope,p,created,successful p⟩
  · rintro ⟨scope,p,created,_⟩
    exact ⟨scope,(creates_iff.mp ⟨p,created⟩).1⟩

end JsProof.Test262.FreshSeal
