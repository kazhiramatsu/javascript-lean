import Test262PromiseBarrierCells

/-!
The remaining-elements record counts unfilled elements and also counts the live loop itself. A successful write or end-of-iteration can publish. An unallocated index has no transition. A repeated call always has a distinct silent transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
structure Gate where
  looping : Bool := true
  slots : Cells := []
  deriving Repr

def Gate.remaining (g : Gate) : Nat :=
  if g.looping then holes g.slots + 1 else holes g.slots

inductive Change where
  | reserve
  | close
  | set (i : Nat) (v : Answer)
  deriving Repr

inductive Signal where
  | wait
  | duplicate
  | publish (answers : List Answer)
  deriving Repr

def Signal.count : Signal → Nat
  | .publish _ => 1
  | _ => 0

def Gate.signal (g : Gate) : Signal :=
  if g.remaining == 0 then
    match collect g.slots with
    | some ys => .publish ys
    | none => .wait
  else .wait

def Gate.next (g : Gate) : Change → Option (Gate × Signal)
  | .reserve =>
    if g.looping then some (⟨true,g.slots ++ [none]⟩,.wait) else none
  | .close =>
    if g.looping then
      let t : Gate := ⟨false,g.slots⟩
      some (t,t.signal)
    else none
  | .set i v =>
    match fill g.slots i v with
    | some ys =>
      let t : Gate := ⟨g.looping,ys⟩
      some (t,t.signal)
    | none =>
      match slot g.slots i with
      | some (some _) => some (g,.duplicate)
      | _ => none

inductive Step : Gate → Change → Gate → Signal → Prop where
  | reserve (xs : Cells) :
    Step ⟨true,xs⟩ .reserve ⟨true,xs ++ [none]⟩ .wait
  | close (xs : Cells) :
    Step ⟨true,xs⟩ .close ⟨false,xs⟩ (Gate.signal ⟨false,xs⟩)
  | set {g : Gate} {i v ys} :
    fill g.slots i v = some ys →
    Step g (.set i v) ⟨g.looping,ys⟩ (Gate.signal ⟨g.looping,ys⟩)
  | duplicate {g : Gate} {i old} (v : Answer) :
    slot g.slots i = some (some old) → Step g (.set i v) g .duplicate

theorem repeated {g : Gate} {i : Nat} {old : Answer}
    (h : slot g.slots i = some (some old)) (v : Answer) :
    g.next (.set i v) = some (g,.duplicate) := by
  cases p : fill g.slots i v with
  | none => simp [Gate.next,p,h]
  | some ys =>
    have e := (committed p).empty
    rw [h] at e
    cases e

theorem Step.eval {g t : Gate} {change : Change} {s : Signal} (h : Step g change t s) :
    g.next change = some (t,s) := by
  cases h with
  | reserve | close => rfl
  | set p => simp [Gate.next,p]
  | duplicate v p => exact repeated p v

theorem next_iff {g t : Gate} {change : Change} {s : Signal} :
    g.next change = some (t,s) ↔ Step g change t s := by
  refine ⟨?_,Step.eval⟩
  intro h
  cases change with
  | reserve =>
    obtain ⟨active,xs⟩ := g
    cases active with
    | false => cases h
    | true => cases h; exact .reserve _
  | close =>
    obtain ⟨active,xs⟩ := g
    cases active with
    | false => cases h
    | true => cases h; exact .close _
  | set i v =>
    cases p : fill g.slots i v with
    | some ys =>
      have n := (Step.set (g := g) p).eval
      rw [n] at h
      cases h
      exact .set p
    | none =>
      cases e : slot g.slots i with
      | none => simp [Gate.next,p,e] at h
      | some x =>
        cases x with
        | none => simp [Gate.next,p,e] at h
        | some z =>
          rw [repeated e v] at h
          cases h
          exact .duplicate _ e

theorem Step.unique {g t u : Gate} {change : Change} {s o : Signal}
    (h : Step g change t s) (k : Step g change u o) : t = u ∧ s = o :=
  Prod.mk.inj (Option.some.inj (h.eval.symm.trans k.eval))

theorem remaining_zero {g : Gate} :
    g.remaining = 0 ↔ g.looping = false ∧ ∃ ys : List Answer, g.slots = ys.map some := by
  obtain ⟨active,xs⟩ := g
  cases active with
  | true =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h
  | false =>
    constructor
    · intro h
      obtain ⟨ys,done⟩ := (holes_zero xs).mp h
      exact ⟨rfl,ys,collect_iff.mp done⟩
    · rintro ⟨_,ys,done⟩
      exact (holes_zero xs).mpr ⟨ys,collect_iff.mpr done⟩

theorem publish_iff {g : Gate} {ys : List Answer} :
    g.signal = .publish ys ↔ g.looping = false ∧ g.slots = ys.map some := by
  constructor
  · intro h
    cases p : g.remaining with
    | succ n => unfold Gate.signal at h; rw [p] at h; cases h
    | zero =>
      obtain ⟨active,zs,done⟩ := remaining_zero.mp p
      have c := collect_iff.mpr done
      unfold Gate.signal at h
      rw [p,c] at h
      cases h
      exact ⟨active,done⟩
  · rintro ⟨active,done⟩
    have p := (remaining_zero (g := g)).mpr ⟨active,ys,done⟩
    unfold Gate.signal
    rw [p,collect_iff.mpr done]
    rfl

theorem Gate.count_if (g : Gate) :
    g.signal.count = if g.remaining == 0 then 1 else 0 := by
  cases p : g.remaining with
  | succ n => unfold Gate.signal; rw [p]; rfl
  | zero =>
    obtain ⟨active,zs,c⟩ := remaining_zero.mp p
    rw [publish_iff.mpr ⟨active,c⟩]
    rfl

end JsProof.Test262.PromiseBarrier
