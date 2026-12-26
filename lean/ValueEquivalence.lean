import ValueModel

/- A shape determines the results of some projections exactly. Normalize
   only these projections, preserving return flags and abrupt outcomes. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

private def argumentOn : Shape → Projection
  | .undef => .fixed .undef
  | .null => .fixed .null
  | .flag b => .fixed (.flag b)
  | .big false => .fixed (.big 0)
  | .nan => .fixed (.number .nan)
  | .zero true => .fixed (.number Number.negZero)
  | .zero false => .fixed (.number Number.posZero)
  | .text n => if n = 0 then .fixed (.text []) else .arg
  | _ => .arg

def normalizeProjection (s : Shape) : Projection → Projection
  | .arg => argumentOn s
  | .fixed d => .fixed d
  | .length => match s with
    | .text n => if n < 8 then .fixed (.number (Number.ofNat n)) else .length
    | _ => .fixed .undef
  | .unit i => match s with
    | .text n =>
      if n < 8 then
        if n ≤ i then .fixed .undef else if n = 1 then .arg else .unit i
      else .unit i
    | _ => .fixed .undef

def normalize (s : Shape) (o : Output Projection) : Output Projection :=
  o.map (normalizeProjection s)

private theorem argument_exact (x : Datum) :
    Projection.apply x (argumentOn x.shape) = x := by
  cases x with
  | big z =>
    by_cases h : z = 0
    · subst z; rfl
    · simp only [Datum.shape, decide_eq_true h, argumentOn, Projection.apply]
  | number n =>
    rcases Number.classify n with rfl | rfl | rfl | ⟨hn,hz,_⟩
    · rfl
    · rfl
    · rfl
    · simp only [Datum.shape, Number.shape, hn, hz, Bool.false_eq_true, ite_false,
        argumentOn, Projection.apply]
  | text t =>
    cases t with
    | nil => rfl
    | cons u t =>
      have pos := (width_lt (by decide : 0 < 8) (u::t).length).mpr (Nat.succ_pos _)
      rw [Datum.shape, argumentOn, ite_eq_right (Nat.ne_of_gt pos), Projection.apply]
  | _ => rfl

private theorem unit_exact (t : Text) (i : Nat) :
    Projection.apply (.text t) (normalizeProjection (.text (width t.length)) (.unit i)) =
    Projection.apply (.text t) (.unit i) := by
  rw [normalizeProjection]
  by_cases short : t.length < 8
  · rw [width, Nat.min_eq_left (Nat.le_of_lt short), ite_eq_left short]
    split
    next missing =>
      rw [Projection.apply,Projection.apply, Text.atUnit_none.mpr missing]
    next present =>
      split
      next one =>
        have zero : i = 0 := Nat.eq_zero_of_le_zero
          (Nat.le_of_lt_succ (one ▸ Nat.lt_of_not_ge present : i < 1))
        subst i
        cases t with
        | nil => contradiction
        | cons u tail =>
          have h : tail.length = 0 := Nat.succ.inj one
          cases List.length_eq_zero_iff.mp h
          rfl
      · rfl
  · rw [width, Nat.min_eq_right (Nat.le_of_not_gt short), ite_eq_right (Nat.lt_irrefl _)]

theorem normalizeProjection_exact (x : Datum) (p : Projection) :
    Projection.apply x (normalizeProjection x.shape p) = Projection.apply x p := by
  cases p with
  | fixed => rfl
  | arg => exact argument_exact x
  | length =>
    cases x with
    | text t =>
      rw [Datum.shape, normalizeProjection]
      rcases Nat.lt_or_ge t.length 8 with small | large
      · rw [width,Nat.min_eq_left (Nat.le_of_lt small),ite_eq_left small]
        rfl
      · rw [width,Nat.min_eq_right large,ite_eq_right (Nat.lt_irrefl _)]
    | number n =>
      simp only [Datum.shape, Number.shape]
      split <;> first | rfl | split <;> rfl
    | _ => rfl
  | unit i =>
    cases x with
    | text t => exact unit_exact t i
    | number n =>
      simp only [Datum.shape, Number.shape]
      split <;> first | rfl | split <;> rfl
    | _ => rfl

theorem normalize_exact (x : Datum) (o : Output Projection) :
    (normalize x.shape o).map (Projection.apply x) = o.map (Projection.apply x) := by
  cases o with
  | ret p t n => rw [normalize,Output.map,Output.map,Output.map,normalizeProjection_exact]
  | _ => rfl

/- Two strings in each nonempty text shape have different code units
   at all observed positions. Width 8 denotes any length at least 8. -/
private def letters (start size : Nat) : Datum :=
  .text ((List.range size).map (fun i => start+i))

def samples : Shape → List Datum
  | .undef => [.undef]
  | .null => [.null]
  | .flag b => [.flag b]
  | .big false => [.big 0]
  | .big true => [.big 1, .big (-1)]
  | .nan => [.number .nan]
  | .zero true => [.number Number.negZero]
  | .zero false => [.number Number.posZero]
  | .num false => [.number Number.posInfinity, .number Number.negInfinity]
  | .num true => [.number (Number.ofNat 1), .number (Number.ofNat 1).negate]
  | .text 0 => [.text []]
  | .text n => [letters 65 (width n), letters 97 (if n = 8 then 9 else width n)]

def Projection.bounded : Projection → Prop
  | .unit i => i < 8
  | _ => True

def Output.bounded : Output Projection → Prop
  | .ret p _ _ => p.bounded
  | _ => True

private def first (s : Shape) : Datum := match samples s with
  | x :: _ => x
  | [] => .undef

private def second (s : Shape) : Datum := match samples s with
  | _ :: y :: _ => y
  | _ => first s

private theorem sample_table : shapes.all (fun s =>
    (samples s).all (fun x => x.wellFormed && decide (x.shape = s))) = true := by
  decide +kernel

theorem sample_valid {s : Shape} {x : Datum} (hs : s ∈ shapes) (hx : x ∈ samples s) :
    x.WellFormed ∧ x.shape = s := by
  have h := (checked_all _ _).mp sample_table s hs
  have checks := (checked_all _ _).mp h x hx
  rw [Bool.and_eq_true,decide_eq_true_eq] at checks
  exact ⟨(Datum.wellFormed_iff _).mp checks.1, checks.2⟩

private theorem members {s : Shape} :
    first s ∈ samples s ∧ second s ∈ samples s := by
  have nonempty : samples s ≠ [] := by
    unfold samples
    split <;> intro eq <;> cases eq
  unfold second first
  cases eq : samples s with
  | nil => exact False.elim (nonempty eq)
  | cons x xs =>
    cases xs with
    | nil => exact ⟨.head _,.head _⟩
    | cons y ys => exact ⟨.head _,.tail _ (.head _)⟩

theorem sample_exists {s : Shape} (hs : s ∈ shapes) :
    ∃ x ∈ samples s, x.WellFormed ∧ x.shape = s :=
  ⟨first s,members.1,sample_valid hs members.1⟩


/- A varying result identifies its source. Lengths are numbers, the
   full text has more than one unit unless width is one, and each of the
   first eight units of the first sample encodes its own index. Constant
   projections are handled for arbitrary data, without enumerating them. -/
private def decodeProjection (s : Shape) (a b : Datum) : Projection :=
  if a = b then .fixed a else
  match s,a with
  | .text _,.number _ => .length
  | .text 1,_ => .arg
  | .text _,.text [u] => .unit (u - 65)
  | _,_ => .arg

private def reconstruct (s : Shape) (p : Projection) : Projection :=
  decodeProjection s (Projection.apply (first s) p) (Projection.apply (second s) p)

private def checkProjection (s : Shape) (p : Projection) :=
  decide (reconstruct s p = normalizeProjection s p)

private def indices : Nat → List Nat
  | 0 => []
  | n+1 => n :: indices n

private theorem index_mem {i n : Nat} (h : i < n) : i ∈ indices n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|eq
    · exact .tail _ (ih lt)
    · subst i
      exact .head _

set_option maxHeartbeats 1000000 in
private theorem check_table : shapes.all (fun s =>
    checkProjection s .arg && checkProjection s .length &&
    (indices 8).all (fun i => checkProjection s (.unit i))) = true := by
  decide +kernel

private theorem reconstruct_exact {s : Shape} (hs : s ∈ shapes)
    {p : Projection} (hp : p.bounded) :
    reconstruct s p = normalizeProjection s p := by
  have h := (checked_all _ _).mp check_table s hs
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  cases p with
  | arg => exact of_decide_eq_true h.1.1
  | length => exact of_decide_eq_true h.1.2
  | unit i =>
    have hi : i < 8 := hp
    exact of_decide_eq_true ((checked_all _ _).mp h.2 i (index_mem hi))
  | fixed d =>
    rw [reconstruct,Projection.apply,Projection.apply,normalizeProjection]
    unfold decodeProjection
    rw [ite_eq_left (Eq.refl _)]

private def decode (s : Shape) (a b : Output Datum) : Output Projection :=
  match a,b with
  | .ret x t n,.ret y _ _ => .ret (decodeProjection s x y) t n
  | _,_ => a.map Projection.fixed

private theorem recover {s : Shape} (hs : s ∈ shapes)
    {o : Output Projection} (ok : o.bounded) :
    decode s (o.map (Projection.apply (first s))) (o.map (Projection.apply (second s))) =
      normalize s o := by
  cases o with
  | ret p t n =>
    change Output.ret (reconstruct s p) t n = .ret (normalizeProjection s p) t n
    rw [reconstruct_exact hs (show p.bounded from ok)]
  | _ => rfl

variable {s : Shape} {a b : Output Projection}

theorem normalize_agree (eq : normalize s a = normalize s b) {x : Datum} (hx : x.shape = s) :
    a.map (Projection.apply x) = b.map (Projection.apply x) := by
  subst s
  rw [← normalize_exact x a, ← normalize_exact x b, eq]

theorem normalize_eq_iff (hs : s ∈ shapes) (ha : a.bounded) (hb : b.bounded) :
    normalize s a = normalize s b ↔
      ∀ x ∈ samples s, a.map (Projection.apply x) = b.map (Projection.apply x) := by
  constructor
  · exact fun eq _ hx => normalize_agree eq (sample_valid hs hx).2
  · intro same
    rw [← recover hs ha, ← recover hs hb, same _ members.1, same _ members.2]

theorem normalize_universal (hs : s ∈ shapes) (ha : a.bounded) (hb : b.bounded) :
    normalize s a = normalize s b ↔
      ∀ x : Datum, x.WellFormed → x.shape = s →
        a.map (Projection.apply x) = b.map (Projection.apply x) := by
  constructor
  · exact fun eq _ _ hx => normalize_agree eq hx
  · intro same
    exact (normalize_eq_iff hs ha hb).mpr fun x hx =>
      same x (sample_valid hs hx).1 (sample_valid hs hx).2

theorem samples_separate (hs : s ∈ shapes) (ha : a.bounded) (hb : b.bounded)
    (ne : normalize s a ≠ normalize s b) :
    ∃ x ∈ samples s, a.map (Projection.apply x) ≠ b.map (Projection.apply x) := by
  by_cases eq : a.map (Projection.apply (first s)) = b.map (Projection.apply (first s))
  · refine ⟨second s,members.2,?_⟩
    intro eq'
    apply ne
    rw [← recover hs ha, ← recover hs hb, eq, eq']
  · exact ⟨first s,members.1,eq⟩

theorem sample_counterexample (hs : s ∈ shapes) (ha : a.bounded) (hb : b.bounded)
    (ne : normalize s a ≠ normalize s b) :
    ∃ x ∈ samples s, x.WellFormed ∧ x.shape = s ∧
      a.map (Projection.apply x) ≠ b.map (Projection.apply x) := by
  obtain ⟨x,hx,diff⟩ := samples_separate hs ha hb ne
  exact ⟨x,hx,(sample_valid hs hx).1,(sample_valid hs hx).2,diff⟩


theorem read_bounded (s : Shape) (a : Atom) (ok : a.supported = true) :
    (s.read a).bounded := by
  cases a with
  | length opt => cases s <;> cases opt <;> exact True.intro
  | unit opt i =>
    cases s with
    | text n =>
      rw [Shape.read]
      split
      · exact (of_decide_eq_true ok : i < 8)
      · exact True.intro
    | _ => cases opt <;> exact True.intro
  | longer => cases s <;> exact True.intro
  | _ => exact True.intro

theorem symbolic_bounded (s : Shape) {e : Tree Atom} (ok : e.all Atom.supported = true) :
    ((symbolic s).eval e).bounded := by
  induction e with
  | leaf a => exact read_bounded s a ok
  | neg e =>
    rw [Interpreter.eval]
    cases (symbolic s).eval e <;> exact True.intro
  | bin op a b left right =>
    rw [Tree.all, Bool.and_eq_true] at ok
    simp only [Interpreter.eval]
    split
    · exact right ok.2
    · exact left ok.1
  | cond c a b test yes no =>
    rw [Tree.all, Bool.and_eq_true, Bool.and_eq_true] at ok
    simp only [Interpreter.eval]
    split
    · exact test ok.1.1
    · exact yes ok.1.2
    · exact no ok.2

/- Equality here includes truth and nullish flags, exceptions, and
   suspended prototype requests. A request does not execute a prototype. -/
theorem eval_equivalence {e f : Tree Atom} (he : e.all Atom.supported = true)
    (hf : f.all Atom.supported = true) :
    (∀ s ∈ shapes, normalize s ((symbolic s).eval e) = normalize s ((symbolic s).eval f)) ↔
      ∀ x : Datum, x.WellFormed → (concrete x).eval e = (concrete x).eval f := by
  constructor
  · intro eq x _
    rw [eval_exact x he,eval_exact x hf]
    exact normalize_agree (eq _ (covers x)) rfl
  · intro same s hs
    apply (normalize_universal hs (symbolic_bounded s he) (symbolic_bounded s hf)).mpr
    intro x hx shape
    subst s
    rw [← eval_exact x he, ← eval_exact x hf]
    exact same x hx

theorem eval_counterexample {e f : Tree Atom} (he : e.all Atom.supported = true)
    (hf : f.all Atom.supported = true) (hs : s ∈ shapes)
    (ne : normalize s ((symbolic s).eval e) ≠ normalize s ((symbolic s).eval f)) :
    ∃ x ∈ samples s, x.WellFormed ∧ x.shape = s ∧
      (concrete x).eval e ≠ (concrete x).eval f := by
  obtain ⟨x,hx,wf,sh,diff⟩ := sample_counterexample hs (symbolic_bounded s he)
    (symbolic_bounded s hf) ne
  refine ⟨x,hx,wf,sh,?_⟩
  rw [eval_exact x he,eval_exact x hf,sh]
  exact diff

end JsProof.Values
