import ObjectProxyDispatch

/-! ECMA-262 (2025) §§7.2.2 and 23.1.2.2. IsArray consults an array
brand and the proxy target slot. No user-visible [[Get]], handler lookup,
prototype access or trap call occurs. Nested live proxies are supported.
A revoked proxy raises TypeError at any depth. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays

structure Brands (S : Type) where
  array : Heap S → ObjectId → Bool
  proxy : Heap S → ObjectId → Proxies.Link

variable {S : Type}

def inspect (b : Brands S) (h : Heap S) (i : ObjectId) : Nat → Option (Completion Bool)
  | 0 => none
  | fuel+1 =>
    match h.node i with
    | none => none
    | some _ =>
      if b.array h i then some (.normal true) else
      match b.proxy h i with
      | .ordinary => some (.normal false)
      | .revoked => some .typeError
      | .live target _ => inspect b h target fuel

def classify (b : Brands S) (h : Heap S) (v : Value) (fuel : Nat) : Option (Completion Bool) :=
  match v with
  | .primitive _ | .symbol _ => some (.normal false)
  | .object i => inspect b h i fuel

def isArray (b : Brands S) (h : Heap S) (v : Value) : Option (Outcome S Bool) :=
  (classify b h v h.nodes.length).map (fun r => (r,h))

inductive Classifies (b : Brands S) (h : Heap S) : Value → Completion Bool → Prop where
  | primitive : Classifies b h (.primitive d) (.normal false)
  | symbol : Classifies b h (.symbol s) (.normal false)
  | array : h.node i = some o → b.array h i = true →
      Classifies b h (.object i) (.normal true)
  | ordinary : h.node i = some o → b.array h i = false → b.proxy h i = .ordinary →
      Classifies b h (.object i) (.normal false)
  | revoked : h.node i = some o → b.array h i = false → b.proxy h i = .revoked →
      Classifies b h (.object i) .typeError
  | proxy : h.node i = some o → b.array h i = false → b.proxy h i = .live j handler →
      Classifies b h (.object j) result → Classifies b h (.object i) result

-- A freshly created proxy can point at any earlier object. This is the
-- only well-foundedness assumption needed for the heap-size fuel bound.
def Brands.Ordered (b : Brands S) (h : Heap S) : Prop :=
  ∀ i o j handler, h.node i = some o → b.array h i = false →
    b.proxy h i = .live j handler → j < i ∧ ∃ target, h.node j = some target

variable {b : Brands S} {h final : Heap S} {v : Value} {i j handler fuel : Nat}
  {o : Object} {result other : Completion Bool}

theorem inspect_sound (ok : inspect b h i fuel = some result) :
    Classifies b h (.object i) result := by
  induction fuel generalizing i with
  | zero => cases ok
  | succ fuel ih =>
    rw [inspect] at ok
    cases node : h.node i with
    | none => rw [node] at ok; cases ok
    | some o =>
      rw [node] at ok
      dsimp only at ok
      cases flag : b.array h i with
      | true => rw [flag] at ok; cases ok; exact .array node flag
      | false =>
        rw [flag] at ok
        cases link : b.proxy h i with
        | ordinary => rw [link] at ok; cases ok; exact .ordinary node flag link
        | revoked => rw [link] at ok; cases ok; exact .revoked node flag link
        | live j g => rw [link] at ok; exact .proxy node flag link (ih ok)

theorem classify_sound (ok : classify b h v fuel = some result) :
    Classifies b h v result := by
  cases v with
  | primitive => cases ok; exact .primitive
  | symbol => cases ok; exact .symbol
  | object => exact inspect_sound ok

theorem Classifies.eventually (ok : Classifies b h v result) :
    ∃ depth, ∀ n, depth ≤ n → classify b h v n = some result := by
  induction ok with
  | primitive | symbol => exact ⟨0,fun _ _ => rfl⟩
  | array node array =>
    refine ⟨1,?_⟩
    rintro (_|fuel) bound
    · cases bound
    · rw [classify,inspect,node]; dsimp only; rw [array]; rfl
  | ordinary node array link | revoked node array link =>
    refine ⟨1,?_⟩
    rintro (_|fuel) bound
    · cases bound
    · rw [classify,inspect,node]; dsimp only; rw [array,link]; rfl
  | proxy node array link _ ih =>
    obtain ⟨depth,later⟩ := ih
    refine ⟨depth+1,?_⟩
    rintro (_|fuel) bound
    · cases bound
    · rw [classify,inspect,node]; dsimp only; rw [array,link]
      exact later fuel (Nat.le_of_succ_le_succ bound)

theorem Classifies.deterministic (first : Classifies b h v result)
    (second : Classifies b h v other) : result = other := by
  obtain ⟨n,left⟩ := first.eventually
  obtain ⟨m,right⟩ := second.eventually
  exact Option.some.inj ((left (n+m) (Nat.le_add_right _ _)).symm.trans
    (right (n+m) (Nat.le_add_left _ _)))

theorem classify_iff : (∃ n, classify b h v n = some result) ↔ Classifies b h v result := by
  constructor
  · rintro ⟨n,ok⟩; exact classify_sound ok
  · intro ok
    obtain ⟨n,later⟩ := ok.eventually
    exact ⟨n,later n (Nat.le_refl _)⟩

theorem inspect_total (valid : b.Ordered h) (node : h.node i = some o) (enough : i < fuel) :
    ∃ r, inspect b h i fuel = some r := by
  induction fuel generalizing i o with
  | zero => cases enough
  | succ fuel ih =>
    rw [inspect,node]
    dsimp only
    cases flag : b.array h i with
    | true => exact ⟨_,rfl⟩
    | false =>
      cases link : b.proxy h i with
      | ordinary | revoked => exact ⟨_,rfl⟩
      | live j g =>
        obtain ⟨early,target,found⟩ := valid i o j g node flag link
        exact ih found (Nat.lt_of_lt_of_le early (Nat.le_of_lt_succ enough))

theorem isArray_sound (ok : isArray b h v = some (result,final)) :
    Classifies b h v result ∧ final = h := by
  rw [isArray] at ok
  cases e : classify b h v h.nodes.length with
  | none => rw [e] at ok; cases ok
  | some r => rw [e] at ok; cases ok; exact ⟨classify_sound e,rfl⟩

theorem isArray_iff (valid : b.Ordered h) :
    isArray b h v = some (result,final) ↔ Classifies b h v result ∧ final = h := by
  refine ⟨isArray_sound,?_⟩
  rintro ⟨steps,rfl⟩
  have total : ∃ r, classify b final v final.nodes.length = some r := by
    cases steps with
    | primitive | symbol => exact ⟨_,rfl⟩
    | array node | ordinary node | revoked node | proxy node =>
      exact inspect_total valid node (Heap.node_lt node)
  obtain ⟨actual,run⟩ := total
  cases (classify_sound run).deterministic steps
  rw [isArray,run]
  rfl

theorem noninterference {b' : Brands S} {h' : Heap S}
    (same : ∀ i o, h.node i = some o → (∃ p, h'.node i = some p) ∧
      b'.array h' i = b.array h i ∧ b'.proxy h' i = b.proxy h i)
    (steps : Classifies b h v result) : Classifies b' h' v result := by
  induction steps with
  | primitive => exact .primitive
  | symbol => exact .symbol
  | array node array =>
    obtain ⟨⟨_,new⟩,flag,_⟩ := same _ _ node
    exact .array new (flag.trans array)
  | ordinary node array link =>
    obtain ⟨⟨_,new⟩,flag,edge⟩ := same _ _ node
    exact .ordinary new (flag.trans array) (edge.trans link)
  | revoked node array link =>
    obtain ⟨⟨_,new⟩,flag,edge⟩ := same _ _ node
    exact .revoked new (flag.trans array) (edge.trans link)
  | proxy node array link _ ih =>
    obtain ⟨⟨_,new⟩,flag,edge⟩ := same _ _ node
    exact .proxy new (flag.trans array) (edge.trans link) ih

end JsProof.Objects.Arrays
