import JValid
namespace JsProof.JSCert.Typed.Total
open Concrete Values
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
theorem okOptVal (x : Option Objects.Value) : (opt T.val x).ok = true := by
  cases x <;> simp [opt,absent,goodAtom,present,T.ok]
theorem okOptBool (x : Option Bool) : (opt flag x).ok = true := by
  cases x <;> simp [opt,absent,goodAtom,present,T.ok,flag]
theorem okComparison (x : Option Bool) : ((x.map flag).getD undef).ok = true := by
  cases x <;> simp [flag,undef,T.ok]
theorem okNormal {x : T} (h : x.ok = true) : (normal x).ok = true := by
  unfold normal
  split
  · exact h
  · exact goodResult _ h (goodAtom _)
def Positions (x : T) : Prop :=
  ∀ k i b, outPositions.find? (fun p => p.1 == x.tag) = some (k,i,b) →
    i < x.args.length ∧ (b = true → (x.atN i).tag = "specret_out" → 0 < (x.atN i).args.length)
theorem outOk {x : T} (h : x.ok = true) (p : Positions x) : (outAt x).ok = true := by
  unfold outAt
  split
  · exact goodAtom _
  · rename_i k i b he
    obtain ⟨l,g⟩ := p k i b he
    have y := okAt h l
    cases b
    · simp [present,T.ok,y]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,beq_iff_eq]
      split
      · rename_i eq
        simp [present,T.ok,okAt y (g rfl eq)]
      · exact goodAtom _
theorem bitsOK {k : String} (h : k ∈ bitFns ++ shifts) (x y : Int) : (bitsOp k x y).ok = true := by
  simp [bitFns,shifts] at h
  rcases h with h|h|h|h|h|h <;> subst k <;> change (T.z _).ok = true <;> simp [T.ok]
theorem mathOK {k : String} (h : k ∈ "JsNumber.add" :: maths) (x y : Number) : (math k x y).ok = true := by
  simp [maths] at h
  rcases h with h|h|h|h|h <;> subst k
  all_goals first | (change (T.val _).ok = true; simp [T.ok]) | skip
  simp only [math,Id.run,beq_self_eq_true,↓reduceIte]
  split <;> first | (change (T.val _).ok = true; simp [T.ok]) | skip
  all_goals repeat' first | (change (T.val _).ok = true; simp [T.ok]) | split
theorem unaryOK {k : String} (h : k ∈ ["add_one","sub_one"]) (n : Number) :
    ((compute {} "apply" [atom k,num n]).getD (.fault "apply")).ok = true := by
  simp at h
  rcases h with rfl|rfl <;> change (T.val _).ok = true <;> simp [T.ok]
theorem convOK {k : String} (h : k ∈ unaryFns) (v : Objects.Value) :
    ((compute {} "apply" [atom k,.val v]).getD (.fault "apply")).ok = true := by
  simp [unaryFns] at h
  rcases h with h|h|h|h|h|h <;> subst k
  all_goals
    cases v
    case' primitive d => cases d
    all_goals change (T.node _ _).ok = true
    all_goals simp [T.ok] <;> simp [absent,goodAtom]
end JsProof.JSCert.Typed.Total
