import ObjectLegacyAccessor

/-!
Ordinary lookup agrees with the descriptor search used by Get. Only the
descriptor is selected here. A lookup never invokes the stored accessor.
Definitions preserve an omitted counterpart and set both common flags.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Legacy
open Properties

variable {S : Type}

def ordinaryOwn (h : Heap S) (i : ObjectId) (k : Key) :
    Option (Outcome S (Option Descriptor)) :=
  (h.node i).map fun o => (.normal (o.own k),h)

def ordinaryParent (h : Heap S) (i : ObjectId) :
    Option (Outcome S (Option ObjectId)) :=
  (h.node i).map fun o => (.normal o.prototype,h)

def ordinaryDefine (h : Heap S) (i : ObjectId) (k : Key) (d : Fields) :
    Option (Outcome S Unit) :=
  (applyOne .object h i k d).map (Outcome.map fun _ => ())

def ordinary (r : Boxing.Realm S) (callable : Heap S → ObjectId → Bool)
    (convert : Heap S → Value → Option (Outcome S Key)) : Operations S :=
  ⟨r,callable,convert,ordinaryOwn,ordinaryParent,ordinaryDefine⟩

def answer (side : Side) : Option Found → Value
  | none => .undef
  | some found => side.select found.descriptor

variable {h t : Heap S} {side : Side} {k : Key} {i fn n : Nat}
  {r : Boxing.Realm S} {callable : Heap S → ObjectId → Bool}
  {convert : Heap S → Value → Option (Outcome S Key)} {hit : Option Found}
  {o after : Object} {d : Fields} {old : Descriptor}

theorem ordinary_lookup (search : Search h i k n hit) :
    Lookup (ordinary r callable convert) side k h i n (.normal (answer side hit),h) := by
  induction search with
  | own node owns =>
    refine Lookup.found (d := _) ?_
    change ordinaryOwn _ _ _ = _
    rw [ordinaryOwn,node,Option.map_some,owns]
  | missing node missing parent =>
    refine Lookup.endOfChain (t := h) ?_ ?_
    · change ordinaryOwn _ _ _ = _
      rw [ordinaryOwn,node,Option.map_some,missing]
    · change ordinaryParent _ _ = _
      rw [ordinaryParent,node,Option.map_some,parent]
  | parent node missing parent _ ih =>
    refine Lookup.next (t := h) ?_ ?_ ih
    · change ordinaryOwn _ _ _ = _
      rw [ordinaryOwn,node,Option.map_some,missing]
    · change ordinaryParent _ _ = _
      rw [ordinaryParent,node,Option.map_some,parent]

theorem ordinary_result (search : Search h i k n hit) :
    lookup (ordinary r callable convert) side k h i n = some (.normal (answer side hit),h) :=
  (ordinary_lookup search).run

theorem valid (side : Side) (fn : Nat) : (side.fields fn).valid = true := by
  cases side <;> rfl

theorem fresh_fields (side : Side) (fn : Nat) :
    (side.fields fn).complete =
      if side = .getter then .accessor (some fn) none true true
      else .accessor none (some fn) true true := by
  cases side <;> rfl

theorem keep_setter (fn : Nat) (g s : Option Nat) (e c : Bool) :
    (Side.getter.fields fn).merge (.accessor g s e c) = .accessor (some fn) s true true := rfl

theorem keep_getter (fn : Nat) (g s : Option Nat) (e c : Bool) :
    (Side.setter.fields fn).merge (.accessor g s e c) = .accessor g (some fn) true true := rfl

theorem own_iff (hit : o.own k = some old) :
    define o k (side.fields fn) = some after ↔
      old.configurable = true ∧ install o k ((side.fields fn).merge old) = after := by
  rw [update_iff hit]
  constructor
  · rintro ⟨_,allowed,change⟩
    obtain (yes|⟨⟨no,_⟩,_⟩) := allowed
    · exact ⟨yes,change⟩
    · cases side <;> cases old <;> cases no
  · rintro ⟨active,changed⟩
    exact ⟨valid _ _,.inl active,changed⟩

theorem definition (node : h.node i = some o) (ok : Applied o k d after) :
    ordinaryDefine h i k d = some (.normal (),h.setNode i after) := by
  rw [ordinaryDefine,applyOne,node]
  dsimp only
  rw [define_iff.mpr ok]
  rfl

theorem fresh (node : h.node i = some o) (missing : o.own k = none)
    (openObject : o.extensible = true) :
    ordinaryDefine h i k (side.fields fn) =
      some (.normal (),h.setNode i (o.put k (side.fields fn).complete)) :=
  definition node (define_iff.mp ((create_iff missing).mpr ⟨valid _ _,openObject,rfl⟩))

theorem replaced (node : h.node i = some o) (hit : o.own k = some old)
    (openProp : old.configurable = true) :
    ordinaryDefine h i k (side.fields fn) =
      some (.normal (),h.setNode i (install o k ((side.fields fn).merge old))) :=
  definition node (define_iff.mp ((own_iff hit).mpr ⟨openProp,rfl⟩))

theorem rejects (node : h.node i = some o)
    (denied : define o k d = none) :
    ordinaryDefine h i k d = some (.typeError,h) := by
  rw [ordinaryDefine,applyOne,node]
  dsimp only
  rw [denied]
  rfl

theorem fixed (node : h.node i = some o) (hit : o.own k = some old)
    (closed : old.configurable = false) :
    ordinaryDefine h i k (side.fields fn) = some (.typeError,h) := by
  apply rejects node
  cases action : define o k (side.fields fn) with
  | none => rfl
  | some after =>
    have must := ((own_iff hit).mp action).1
    rw [closed] at must
    cases must

theorem closed (node : h.node i = some o) (missing : o.own k = none)
    (stopped : o.extensible = false) :
    ordinaryDefine h i k (side.fields fn) = some (.typeError,h) := by
  apply rejects node
  cases action : define o k (side.fields fn) with
  | none => rfl
  | some after =>
    have must := ((create_iff missing).mp action).2.1
    rw [stopped] at must
    cases must

end JsProof.Objects.Legacy
