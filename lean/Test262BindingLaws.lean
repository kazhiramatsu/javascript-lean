import Test262BindingCorrect

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
Rest destructuring has a final done step. The derivation below has no
fuel parameter. A successful finite collection exhibits every actual
iterator step, including its effects. Conversely, a derivation with n
values works at any limit strictly greater than n.
-/

inductive Drained : Cursor → State → List Value → State → Prop where
  | endStep : (step true it).run s = some (.ok none,t) → Drained it s [] t
  | next : (step true it).run s = some (.ok (some (v,next)),u) →
      Drained next u vs t → Drained it s (v :: vs) t

theorem collect_iff {fuel it s values t} :
    (collect fuel it).run s = some (.ok values,t) ↔
    Drained it s values t ∧ values.length < fuel := by
  induction fuel generalizing s it values with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_zero _ h.2)
  | succ n ih =>
    constructor
    · intro h
      rw [collect, bind_normal_iff] at h
      obtain ⟨out,u,head,remain⟩ := h
      cases out with
      | none =>
        change some (Except.ok ([] : List Value), u) = some (.ok values,t) at remain
        cases remain
        exact ⟨.endStep head,Nat.zero_lt_succ _⟩
      | some pair =>
        rcases pair with ⟨v,next⟩
        change (collect n next >>= fun vs => pure (v :: vs) : Action (List Value)).run u = _ at remain
        obtain ⟨vs,w,more,last⟩ := bind_normal_iff.mp remain
        change some (Except.ok (v :: vs),w) = some (.ok values,t) at last
        cases last
        exact ⟨.next head (ih.mp more).1, Nat.succ_lt_succ (ih.mp more).2⟩
    · rintro ⟨done,enough⟩
      rw [collect]
      cases done with
      | endStep stop =>
        rw [normal_bind stop]
        rfl
      | next first more =>
        rw [normal_bind first]
        exact bind_normal_iff.mpr ⟨_,_,ih.mpr ⟨more, Nat.lt_of_succ_lt_succ enough⟩, rfl⟩

theorem Drained.unique {it s xs ys a b} (left : Drained it s xs a) (right : Drained it s ys b) :
    xs = ys ∧ a = b := by
  have l := (collect_iff (fuel := xs.length + ys.length + 1)).mpr
    ⟨left,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  have r := (collect_iff (fuel := xs.length + ys.length + 1)).mpr
    ⟨right,Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩
  cases l.symm.trans r
  exact ⟨rfl,rfl⟩

theorem collect_short {fuel it s vs t} (done : Drained it s vs t) (short : fuel ≤ vs.length) :
    (collect fuel it).run s = none := by
  induction done generalizing fuel with
  | endStep last =>
    have := Nat.eq_zero_of_le_zero short
    subst fuel
    rfl
  | next head _ ih =>
    cases fuel with
    | zero => rfl
    | succ n =>
      rw [collect,normal_bind head]
      exact unknown_bind (ih (Nat.le_of_succ_le_succ short)) _

def stepped : Nat → State → State
  | 0, s => s
  | n+1, s => stepped n (s.push (.step true))

theorem array_drain (xs : List Value) (s : State) :
    Drained (.array xs) s xs (stepped (xs.length + 1) s) := by
  induction xs generalizing s with
  | nil => exact .endStep rfl
  | cons v vs ih => exact .next (array_yield s v vs) (ih _)

theorem array_rest_complete (xs : List Value) (s : State) :
    (restValues (.array xs)).run s = some (.ok xs, stepped (xs.length + 1) s) :=
  collect_iff.mpr ⟨array_drain xs s,Nat.lt_succ_self _⟩

theorem array_rest_allocates (xs : List Value) (s : State) (k : BindValue) (target : Pattern) :
    (bindItems k [.rest target] (.array xs)).run s =
      (k target (.obj s.nextId)).run ((stepped (xs.length + 1) s).allocate (.array xs)) := by
  have same (n : Nat) (u : State) : (stepped n u).nextId = u.nextId := by
    induction n generalizing u with
    | zero => rfl
    | succ _ ih => exact ih _
  rw [bindItems,normal_bind (array_rest_complete xs s)]
  change (k target (.obj (stepped (xs.length + 1) s).nextId)).run _ = _
  rw [same]

-- The object fragment supplies an ordered list of fields. A retained
-- getter is read once at its position, followed by storing a data value.
-- Skipping a field has no evaluation premise and passes on the same state.
inductive Copied (id : Nat) (excluded : List Key) : State → Fields → State → Fields → Prop where
  | done : Copied id excluded s [] s []
  | skip : (excluded.contains key || !field.visible) = true →
      Copied id excluded s rest t output →
      Copied id excluded s ((key,field) :: rest) t output
  | keep : (excluded.contains key || !field.visible) = false →
      (readField id key field).run s = some (.ok v,afterRead) →
      Copied id excluded (afterRead.push (.copy key)) rest t output →
      Copied id excluded s ((key,field) :: rest) t ((key,.data v true) :: output)

theorem copy_iff {id excluded s input t output} :
    (copy id excluded input).run s = some (.ok output,t) ↔ Copied id excluded s input t output := by
  induction input generalizing s output with
  | nil =>
    constructor
    · intro h; cases h; exact .done
    · intro h; cases h; rfl
  | cons pair rest ih =>
    rcases pair with ⟨key,field⟩
    constructor
    · intro h
      rw [copy] at h
      cases seen : excluded.contains key || !field.visible with
      | true =>
        rw [seen] at h
        exact .skip seen (ih.mp h)
      | false =>
        rw [seen] at h
        obtain ⟨v,u,read,rest⟩ := bind_normal_iff.mp h
        obtain ⟨out,w,tail,last⟩ := bind_normal_iff.mp
          (show (copy id excluded _ >>= fun xs => pure ((key, Field.data v true) :: xs) : Action Fields).run
            (u.push (.copy key)) = _ from rest)
        change some (Except.ok ((key,Field.data v true) :: out),w) = some (.ok output,t) at last
        cases last
        exact .keep seen read (ih.mp tail)
    · intro h
      cases h with
      | skip skipped tail =>
        rw [copy, skipped]
        exact ih.mpr tail
      | keep accepted read tail =>
        rw [copy, accepted]
        exact bind_normal_iff.mpr ⟨_,_,read,bind_normal_iff.mpr ⟨(),_,rfl,
          bind_normal_iff.mpr ⟨_,_,ih.mpr tail,rfl⟩⟩⟩

def retained (excluded : List Key) : Fields → List Key
  | [] => []
  | (key,field) :: rest =>
    if excluded.contains key || !field.visible then retained excluded rest
    else key :: retained excluded rest

theorem Copied.order {id excluded s input t output} (h : Copied id excluded s input t output) :
    output.map Prod.fst = retained excluded input := by
  induction h with
  | done => rfl
  | skip ignored _ ih => rw [retained, ignored]; exact ih
  | keep accepted _ _ ih => rw [retained, accepted, List.map_cons, ih]; rfl

def enumerableData : Fields → Bool
  | [] => true
  | (_, .data _ true) :: rest => enumerableData rest
  | _ => false

theorem Copied.only_data {id excluded s input t output} (h : Copied id excluded s input t output) :
    enumerableData output = true := by
  induction h with
  | done => rfl
  | skip _ _ ih => exact ih
  | keep _ _ _ ih => exact ih

theorem getter_abrupt {id k e code s t visible excluded rest}
    (retain : (excluded.contains k || !visible) = false)
    (bad : (straight code).run (s.push (.get id k)) = some (.error e,t)) :
    (copy id excluded ((k,.getter code visible) :: rest)).run s = some (.error e,t) := by
  have read : (readField id k (.getter code visible)).run s = some (.error e,t) := bad
  rw [copy,Field.visible,retain]
  exact abrupt_bind read _

theorem Observed.caught_effects {a s e t} (h : Observed a s (some e) t) :
    ∃ u, a.run s = some (.error e,u) ∧ t.heap = u.heap ∧ t.globals = u.globals ∧
      t.history = .asserted :: u.history ∧ t.checks = u.checks + 1 := by
  cases h with
  | caught raised => exact ⟨_,raised,rfl,rfl,rfl,rfl⟩

theorem private_instance_order (gen : Bool) (s : State) :
    (enter (.classMethod false true gen)).run s =
      some (.ok (),((s.push .constructed).push (.getter false)).push (.checkedBrand false)) := rfl

theorem private_static_order (gen : Bool) (s : State) :
    (enter (.classMethod true true gen)).run s =
      some (.ok (),(s.push (.getter true)).push (.checkedBrand true)) := rfl

end JsProof.Test262.Destructuring
