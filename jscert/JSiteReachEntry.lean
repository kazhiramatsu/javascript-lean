import JSiteReachTransfer

/-!
For an intermediate root, the Invariant.At input contract constrains
both live state regions and each saved completion. Check the exceptional
and nested slots against constructor signatures independently.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total SiteModel OutSelection
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {a : Ty} {ts : List Ty} {xs : List T} {s x y : T} {k : String} {i : Nat}

theorem noNestedEmpty (sig : Signature k [] a) (visible : channel a = true) :
    embedded k = [] := by
  cases sig <;> rename_i group <;> cases group <;> first | contradiction | exact rfl

theorem embeddedChecked (sig : Signature k ts a)
    (rt : route k ts.length = some (k,ts.length,"node"))
    (visible : channel a = true) (hit : i ∈ embedded k) :
    ts[i]? = some .t_ext_expr := by
  have pos : ts ≠ [] := by
    rintro rfl
    rw [noNestedEmpty sig visible] at hit
    cases hit
  have read := reads (checked sig rt) visible pos
  suffices (expected k 1 .t_expr).bind (fun types => types[i]?) = some .t_ext_expr by
    rw [read] at this
    exact this
  unfold embedded at hit
  split at hit <;> simp at hit
  all_goals first | exact hit ▸ rfl | rcases hit with rfl|rfl <;> rfl

def Prepared (s x : T) : Prop :=
  Direct s x ∧ ∀ i ∈ embedded x.tag, Invariant.Code s .t_ext_expr (x.atN i)

theorem preparedNode (ok : Invariant.StateOK s)
    (sig : Signature k ts a) (rt : route k ts.length = some (k,ts.length,"node"))
    (visible : channel a = true) (args : Invariant.Codes s ts xs) :
    Prepared s (.node k xs) := by
  constructor
  · intro l i b hit
    have pick := selected sig rt visible (l:=l) (i:=i) (b:=b) hit
    cases b
    · obtain ⟨v,h⟩ := fromOut (project (k:=k) args (direct pick)).2
      exact fun _ => posted ok v h
    · obtain ⟨_,ty⟩ := wrapped pick
      obtain ⟨v,h⟩ := fromReply (project (k:=k) args ty).2
      exact fun _ => replied ok v h
  · intro i mem
    exact (project (k:=k) args (embeddedChecked sig rt visible mem)).2

theorem preparedSource (ok : Invariant.StateOK s) (visible : channel a = true)
    (h : Invariant.Source a x) : Prepared s x := by
  cases h with
  | node _ sig rt args => exact preparedNode ok sig rt visible (Negatives.sourceCodes s args)
  | forIn | forInVar =>
    refine ⟨?_,?_⟩
    · intro l i b bad
      change none = some (l,i,b) at bad
      cases bad
    · intro i bad
      change i ∈ ([] : List Nat) at bad
      cases bad
  | _ => contradiction

theorem prepared (ok : Invariant.StateOK s) (visible : channel a = true)
    (h : Invariant.Code s a x) : Prepared s x := by
  cases h with
  | node sig rt args => exact preparedNode ok sig rt visible args
  | source h => exact preparedSource ok visible h
  | expr h => exact preparedSource ok rfl h
  | stat h => exact preparedSource ok rfl h
  | prog h => exact preparedSource ok rfl h
  | answer h => cases h <;> contradiction
  | _ => contradiction

theorem controlOfInput (ok : Invariant.StateOK s) (visible : channel a = true)
    (h : Invariant.Code s a x) : Control s x := by
  intro y path
  induction path generalizing a with
  | self => exact (prepared ok visible h).1
  | descend mem _ ih => exact ih rfl ((prepared ok visible h).2 _ mem)

def initialState : Judgment → T
  | .javascript _ _ => initial
  | .prog s _ _ _ | .stat s _ _ _ | .expr s _ _ _ | .spec s _ _ _ => s.val

theorem ofInput {g : Judgment} (ok : Invariant.InputOK g) : Entry (initialState g) g := by
  cases g with
  | javascript => rfl
  | _ => exact ⟨Retains.refl _,controlOfInput ok.state rfl ok.code⟩

end JsProof.JSCert.Typed.Reach
