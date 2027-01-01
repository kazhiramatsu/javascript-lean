import JSiteTyped

/-!
Argument extraction in JsPrettyInterm.v, lines 1692–1705, on raw T lists.
The relation below is a separate transcription. It is related to the
Boolean guards by a proof of their equivalent success conditions.
-/
namespace JsProof.JSCert.Typed.Arguments
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false

inductive Prefix : List T → List T → Prop where
  | stop : Prefix xs []
  | missing : Prefix [] ys → Prefix [] (undef :: ys)
  | take : Prefix xs ys → Prefix (v :: xs) (v :: ys)

inductive Split : List T → T → List T → Prop where
  | empty : Split [] undef []
  | next : Split (v :: vs) v vs

def Agrees (xs ys : List T) : Prop :=
  ∀ (i : Nat) x, ys[i]? = some x → x = xs[i]?.getD undef

def padded : List T → Nat → List T
  | _, 0 => []
  | xs, n+1 => xs.headD undef :: padded xs.tail n

variable {xs ys : List T} {x y : T}

theorem split_iff : Split xs x ys ↔ x = xs.headD undef ∧ ys = xs.tail := by
  constructor
  · intro h; cases h <;> exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    cases xs
    · exact .empty
    · exact .next

theorem cons_iff : Prefix xs (y :: ys) ↔ y = xs.headD undef ∧ Prefix xs.tail ys := by
  constructor
  · intro h; cases h <;> exact ⟨rfl,by assumption⟩
  · rintro ⟨rfl,h⟩
    cases xs
    · exact .missing h
    · exact .take h

theorem prefix_iff : Prefix xs ys ↔ ys = padded xs ys.length := by
  induction ys generalizing xs with
  | nil => exact ⟨fun _ => rfl,fun _ => .stop⟩
  | cons y ys ih => rw [cons_iff,ih]; simp only [List.length_cons,padded,List.cons.injEq]

theorem agrees_cons : Agrees xs (y :: ys) ↔ y = xs.headD undef ∧ Agrees xs.tail ys := by
  constructor
  · intro h
    have hd := h 0 y rfl
    refine ⟨by cases xs <;> exact hd, ?_⟩
    intro i v p
    rw [List.getElem?_tail]
    exact h (i+1) v p
  · rintro ⟨rfl,h⟩ i v p
    cases i with
    | zero =>
      cases Option.some.inj p
      cases xs <;> rfl
    | succ i => simpa using h i v p

theorem agreement : Agrees xs ys ↔ Prefix xs ys := by
  induction ys generalizing xs with
  | nil => exact ⟨fun _ => .stop,fun _ i _ p => by simp at p⟩
  | cons y ys ih => rw [agrees_cons,cons_iff,ih]

theorem zip_iff :
    (ys.zipIdx.all fun z => z.1 == xs[z.2]?.getD undef) = true ↔ Prefix xs ys := by
  rw [List.all_eq_true,← agreement]
  constructor
  · intro h i x p
    exact (T.beq_iff _ _).mp (h (x,i) (List.mem_zipIdx_iff_getElem?.mpr p))
  · intro h z p
    exact (T.beq_iff _ _).mpr (h _ _ (List.mem_zipIdx_iff_getElem?.mp p))

theorem padded_length (xs : List T) (n : Nat) : (padded xs n).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [padded, ih]

theorem extract (xs : List T) (n : Nat) : Prefix xs (padded xs n) := by
  rw [prefix_iff,padded_length]

theorem unique (l : Prefix xs ys) (r : Prefix xs zs) (width : ys.length = zs.length) :
    ys = zs := by
  exact (prefix_iff.mp l).trans ((congrArg (padded xs) width).trans (prefix_iff.mp r).symm)

theorem accepts {k : String} {b : Bool}
    (routeOK : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some (flag b)) :
    op {} k xs = yes ↔ xs.all T.ok = true ∧ b = true := by
  unfold route at routeOK
  cases ok : xs.all T.ok <;> cases b <;> simp [op,ok,routeOK,eq,yes,flag]

abbrev Values := E (.seq .t_value)
abbrev Argument := E .t_value
abbrev Partition := E (.pair .t_value (.seq .t_value))

theorem from_iff (actual requested : Values) :
    holds (F.arguments_from_2 actual requested) ↔
      Safe actual ∧ Safe requested ∧ Prefix actual.val.args requested.val.args := by
  have h := accepts (xs:=[actual.val,requested.val]) (k:="arguments_from")
    (b:=requested.val.args.zipIdx.all fun z => z.1 == actual.val.args[z.2]?.getD undef) r85 rfl
  rw [zip_iff] at h
  change op {} "arguments_from" [actual.val,requested.val] = yes ↔ _
  simpa [Safe, actual.property, requested.property, and_assoc] using h

theorem rest_iff (actual : Values) (p : Partition) :
    holds (F.arguments_first_and_rest_2 actual p) ↔
      Safe actual ∧ Safe p ∧
      p.val = pair (actual.val.args.headD undef) (ls actual.val.args.tail) := by
  have h := accepts (xs:=[actual.val,p.val]) (k:="arguments_first_and_rest")
    (b:=p.val == pair (actual.val.args.headD undef) (ls actual.val.args.tail)) r84 rfl
  rw [T.beq_iff] at h
  change op {} "arguments_first_and_rest" [actual.val,p.val] = yes ↔ _
  simpa [Safe, actual.property, p.property, and_assoc] using h

/-- Neither test can accept when an input or a requested binding has failed. -/
theorem rejects_failure (actual requested : Values)
    (failed : actual.val.ok = false ∨ requested.val.ok = false) :
    ¬ holds (F.arguments_from_2 actual requested) := by
  intro h
  obtain ⟨a,b,_⟩ := (from_iff actual requested).mp h
  rcases failed with e | e
  · exact Bool.false_ne_true (e.symm.trans a.2)
  · exact Bool.false_ne_true (e.symm.trans b.2)

theorem layout (actual : Values) (h : Safe actual) :
    actual.val = ls actual.val.args := by
  obtain ⟨ys,e⟩ := (Stored.typed actual.property).1 rfl h.2
  rw [e]; rfl

theorem elements (actual : Values) (h : Safe actual) (x : T) (mem : x ∈ actual.val.args) :
    Has .t_value x ∧ x.ok = true := by
  have e := layout actual h
  have val := (show Has (.seq .t_value) (ls actual.val.args) from by
    exact e ▸ actual.property)
  have clean : (ls actual.val.args).ok = true := (congrArg T.ok e).symm.trans h.2
  exact ⟨.member val mem, List.all_eq_true.mp (by simpa [ls, T.ok] using clean) x mem⟩

end JsProof.JSCert.Typed.Arguments
