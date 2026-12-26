import ObjectIsArray

/-! Exact endpoints of proxy traversal. An array prototype in the
ordinary prototype chain does not affect the brand of the current
object. A live proxy chain ending at a revoked proxy raises TypeError. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays

variable {S : Type}

inductive Targets (b : Brands S) (h : Heap S) : ObjectId → ObjectId → Prop where
  | here : Targets b h i i
  | follow : h.node i = some o → b.array h i = false → b.proxy h i = .live j handler →
      Targets b h j k → Targets b h i k

variable {b : Brands S} {h : Heap S} {i k : ObjectId} {result : Completion Bool}

theorem Targets.lift (path : Targets b h i k) (endValue : Classifies b h (.object k) result) :
    Classifies b h (.object i) result := by
  induction path with
  | here => exact endValue
  | follow node ordinary link _ ih => exact .proxy node ordinary link (ih endValue)

def Endpoint (b : Brands S) (h : Heap S) (i : ObjectId) : Completion Bool → Prop
  | .normal true => b.array h i = true
  | .normal false => b.array h i = false ∧ b.proxy h i = .ordinary
  | .typeError => b.array h i = false ∧ b.proxy h i = .revoked
  | .throwValue _ => False

private theorem endpoint_of {v : Value} (steps : Classifies b h v result)
    (object : v = .object i) :
    ∃ k o, Targets b h i k ∧ h.node k = some o ∧ Endpoint b h k result := by
  induction steps generalizing i with
  | primitive | symbol => cases object
  | array node flag =>
    cases object
    exact ⟨_,_,.here,node,flag⟩
  | ordinary node flag link | revoked node flag link =>
    cases object
    exact ⟨_,_,.here,node,flag,link⟩
  | proxy node flag link _ ih =>
    cases object
    obtain ⟨k,o,path,found,stop⟩ := ih rfl
    exact ⟨k,o,.follow node flag link path,found,stop⟩

theorem endpoint_iff :
    Classifies b h (.object i) result ↔
      ∃ k o, Targets b h i k ∧ h.node k = some o ∧ Endpoint b h k result := by
  constructor
  · intro steps
    exact endpoint_of steps rfl
  · rintro ⟨k,o,path,node,stop⟩
    apply path.lift
    cases result with
    | normal flag =>
      cases flag with
      | true => exact .array node stop
      | false => exact .ordinary node stop.1 stop.2
    | typeError => exact .revoked node stop.1 stop.2
    | throwValue => exact False.elim stop

theorem true_iff : Classifies b h (.object i) (.normal true) ↔
    ∃ k o, Targets b h i k ∧ h.node k = some o ∧ b.array h k = true :=
  endpoint_iff

theorem revoked_iff : Classifies b h (.object i) .typeError ↔
    ∃ k o, Targets b h i k ∧ h.node k = some o ∧
      b.array h k = false ∧ b.proxy h k = .revoked :=
  endpoint_iff

theorem no_traps (left right : Proxies.Hooks S)
    (array : Heap S → ObjectId → Bool) (same : ∀ i, left.link h i = right.link h i)
    (v : Value) :
    Classifies ⟨array,left.link⟩ h v result ↔ Classifies ⟨array,right.link⟩ h v result :=
  ⟨noninterference (fun i o node => ⟨⟨o,node⟩,rfl,(same i).symm⟩),
   noninterference (fun i o node => ⟨⟨o,node⟩,rfl,same i⟩)⟩

end JsProof.Objects.Arrays
