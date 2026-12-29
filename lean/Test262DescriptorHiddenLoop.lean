import Test262PrototypeChain

/-! An asserted absence inside for-in is justified for the complete
traversal. In particular, a hidden nearer key can shadow an enumerable
ancestor. No getter is invoked upon visiting a descriptor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorHidden
open Objects
open Values (Text)
open DescriptorScripts (Statement Store)
open PrototypeChain (budget body Bounded)

def omitted (k : Text) : List Text → Bool
  | [] => true
  | n::xs => decide (k ≠ n) && omitted k xs

theorem omitted_iff {ks : List Text} : omitted k ks = true ↔ k ∉ ks := by
  induction ks with
  | nil =>
    constructor
    · intro _ impossible; cases impossible
    · intro _; rfl
  | cons key ks ih =>
    rw [omitted,Bool.and_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro ⟨different,absent⟩ mem
      rcases List.mem_cons.mp mem with same | later
      · exact different same
      · exact absent later
    · intro absent
      exact ⟨fun same => absent (List.mem_cons.mpr (.inl same)),
        fun later => absent (List.mem_cons.mpr (.inr later))⟩

def Hidden (h : Store) (i : ObjectId) (k : Text) :=
  ¬ ∃ depth owner d, Search h i (.string k) depth (some ⟨owner,d⟩) ∧ d.enumerable = true

theorem hidden_iff {h : Store} (ran : ForIn.Walk (body x []) h (ForIn.start i) keys t) :
    omitted k keys = true ↔ Hidden h i k := by
  rw [omitted_iff]
  have iff := PrototypeChain.exact_keys ran k
  exact ⟨fun absent hit => absent (iff.mpr hit),fun hidden mem => hidden (iff.mp mem)⟩

def walk (h : Store) (x obj : String) (forbidden : Text) : Option Store := do
  let .object i ← DescriptorScripts.lookup h obj | none
  let (keys,t) ← ForIn.run (body x []) (budget h) h (ForIn.start i)
  guard (omitted forbidden keys)
  return t

def Checked (h : Store) (x obj : String) (forbidden : Text) (t : Store) :=
  ∃ i keys, DescriptorScripts.lookup h obj = some (.object i) ∧
    Bounded (body x []) (budget h) h (ForIn.start i) keys t ∧
    ForIn.Walk (body x []) h (ForIn.start i) keys t ∧ Hidden h i forbidden ∧
    keys.Nodup ∧ t.nodes = h.nodes

theorem walk_iff : walk h x obj k = some t ↔ Checked h x obj k t := by
  unfold walk
  constructor
  · intro ok
    obtain ⟨v,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive _ | symbol _ => cases rest
    | object i =>
      obtain ⟨⟨keys,u⟩,ran,checked⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨absent,last⟩ := DescriptorScripts.guard_then.mp checked
      cases last
      have actual := ForIn.sound ran
      exact ⟨i,keys,hit,PrototypeChain.bounded_iff.mp ran,actual,(hidden_iff actual).mp absent,
        actual.once,PrototypeChain.frame actual⟩
  · rintro ⟨_,_,hit,bounded,ran,hidden,_⟩
    exact Assign.bind_some_iff.mpr ⟨_,hit,Assign.bind_some_iff.mpr
      ⟨_,PrototypeChain.bounded_iff.mpr bounded,
        DescriptorScripts.guard_then.mpr ⟨(hidden_iff ran).mpr hidden,rfl⟩⟩⟩

inductive Item where
  | regular (s : Statement)
  | loop (index obj : String) (forbidden : Text)
  deriving Lean.ToExpr, Repr

end JsProof.Test262.DescriptorHidden
