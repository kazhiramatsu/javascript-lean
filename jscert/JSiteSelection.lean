import JSitePositions

/-!
Extraction for program, statement, expression, and specification
continuations. The selected value is always a real outcome, either stored
directly or inside an abrupt reply. A successful reply is not intercepted.
-/
namespace JsProof.JSCert.Typed.OutSelection
open Concrete Total Invariant SiteModel
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option Elab.async false
set_option backward.match.sparseCases false

variable {k l : String} {ts : List Ty} {xs : List T}
variable {a : Ty} {s c x y : T} {i : Nat} {b : Bool}

def Observed (s x : T) : Prop :=
  x = absent ∨ ∃ o, x = present o ∧ Invariant.Outcome o ∧ Advances s o

structure Verified (s x : T) : Prop where
  catches : catchesWidth x.tag ≤ x.args.length
  positions : Positions x
  result : Observed s (outAt x)

theorem project (h : Codes s ts xs) (index : ts[i]? = some a) :
    i < xs.length ∧ Code s a ((T.node k xs).atN i) := by
  induction h using Codes.rec (motive_1:=fun _ _ _ => True) generalizing i with
  | noArgs => simp at index
  | args v _ _ tail =>
    cases i with
    | zero =>
      simp at index; cases index
      exact ⟨Nat.zero_lt_succ _,v⟩
    | succ i =>
      have step := tail (i:=i) index
      exact ⟨Nat.succ_lt_succ step.1,step.2⟩
  | _ => trivial

theorem fromReply (h : Code s (.reply a) x) :
    Invariant.Reply a x ∧ ReplyAdvances s x := by
  cases h with
  | source h => cases h with | node invalid _ _ _ => contradiction
  | answer h => cases h
  | node sig rt _ => exact False.elim (checked sig rt).layout
  | reply ok later => exact ⟨ok,later⟩

theorem fromOut (h : Code s .t_out x) : Invariant.Outcome x ∧ Advances s x := by
  cases h with
  | source h => cases h with | node invalid _ _ _ => contradiction
  | answer h => cases h
  | node sig rt _ => exact False.elim (checked sig rt).layout
  | out ok later => exact ⟨ok,later⟩

theorem decode (h : Code s (.reply a) x) :
    (x.tag = "specret_out" → 0 < x.args.length) ∧
      Observed s (if (x.tag == "specret_out") then present (x.atN 0) else absent) := by
  obtain ⟨reply,later⟩ := fromReply h
  cases reply with
  | abrupt ok _ => exact ⟨fun _ => Nat.zero_lt_succ _,.inr ⟨_,rfl,ok,later⟩⟩
  | returned _ _ => exact ⟨fun _ => Nat.zero_lt_succ _,.inl rfl⟩

theorem projection (sig : Signature k ts a)
    (rt : route k ts.length = some (k,ts.length,"node")) (visible : channel a = true)
    (args : Codes s ts xs) (hit : plan k = some (l,i,b)) :
    let y := (T.node k xs).atN i
    i < xs.length ∧ (b = true → y.tag = "specret_out" → 0 < y.args.length) ∧
      Observed s (if !b then present y else if y.tag == "specret_out" then present (y.atN 0) else absent) := by
  have pick := selected sig rt visible hit
  cases b with
  | false =>
    have read := project (k:=k) args (direct pick)
    exact ⟨read.1,fun bad => by contradiction,.inr ⟨_,rfl,fromOut read.2⟩⟩
  | true =>
    obtain ⟨_,type⟩ := wrapped pick
    have read := project (k:=k) args type
    have out := decode read.2
    exact ⟨read.1,fun _ => out.1,out.2⟩

theorem stored (sig : Signature k ts a)
    (rt : route k ts.length = some (k,ts.length,"node")) (visible : channel a = true)
    (args : Codes s ts xs) : Verified s (.node k xs) := by
  refine ⟨?_,?_,?_⟩
  · change catchesWidth k ≤ xs.length
    rw [Negatives.codesWidth args]
    exact wide sig rt visible
  · intro l i b hit
    have h := projection sig rt visible args (l:=l) (i:=i) (b:=b) hit
    exact ⟨h.1,h.2.1⟩
  · unfold outAt
    split
    · exact .inl rfl
    · rename_i l i b hit
      exact (projection sig rt visible args (l:=l) (i:=i) (b:=b) hit).2.2

theorem source (s : T) (visible : channel a = true) (h : Source a x) : Verified s x := by
  cases h with
  | node _ sig rt args => exact stored sig rt visible (Negatives.sourceCodes s args)
  | forIn | forInVar =>
    refine ⟨Nat.zero_le _,?_,.inl rfl⟩
    intro l i b bad
    change none = some (l,i,b) at bad
    contradiction
  | _ => contradiction

theorem code (visible : channel a = true) (h : Code s a x) : Verified s x := by
  cases h with
  | node sig rt args => exact stored sig rt visible args
  | source h => exact source s visible h
  | expr h => exact source s rfl h
  | stat h => exact source s rfl h
  | prog h => exact source s rfl h
  | answer h => cases h <;> contradiction
  | _ => contradiction

theorem entered (visible : channel a = true) (h : Invariant.At s c a x) :
    Verified s x := code visible h.code

theorem extracted (verified : Verified s x) (seen : outAt x = present y) :
    Invariant.Outcome y ∧ Advances s y := by
  rcases verified.result with none|⟨o,eq,ok⟩
  · rw [seen] at none; simp [present,absent,atom] at none
  · rw [seen] at eq
    simp [present] at eq
    exact eq.symm ▸ ok

end JsProof.JSCert.Typed.OutSelection
