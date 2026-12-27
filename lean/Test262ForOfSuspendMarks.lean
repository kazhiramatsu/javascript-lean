import Test262ForOfSuspendCount

/-!
Arbitrary finite histories preserve the relationship between
assigned values, entered bodies and completed bodies. In a suspended
body exactly one more entry than exit is visible. The final increment
occurs once, after the last resumed body leaves.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Suspend
def between (place : Place) (n : Nat) : Marks :=
  ⟨n,n,if place.guarded then n else 0,0⟩

def expected (p : Code) : Marks := (between p.place p.values.length).finish p.place

def Valid (p : Code) (s : State) : Prop :=
  match s.status with
  | .ready xs => ∃ n, s.marks = between p.place n ∧ n + xs.length = p.values.length
  | .suspended _ xs _ =>
    ∃ n, s.marks = (between p.place n).enter ∧ (n+1) + xs.length = p.values.length
  | .completed => s.marks = expected p

theorem initial (p : Code) : Valid p p.start := by
  refine ⟨0,?_,Nat.zero_add _⟩
  change Marks.mk 0 0 0 0 = between p.place 0
  cases p.place <;> rfl

theorem round_end (place : Place) (n) :
    (between place n).enter.leave place = between place (n+1) := by
  cases place <;> rfl

theorem open_valid {p : Code} {marks n} {xs : List Scalar}
    (trace : List Event) (count : marks = between p.place n)
    (size : n + xs.length = p.values.length) :
    Valid p (openRound p marks trace xs).2 := by
  cases xs with
  | nil =>
    change n = p.values.length at size
    change Marks.finish marks p.place = expected p
    rw [count,size]
    rfl
  | cons x xs =>
    refine ⟨n,congrArg Marks.enter count,?_⟩
    rw [Nat.succ_add]
    exact size

theorem preserved {p : Code} {s : State} (ok : Valid p s) :
    Valid p (resume p s).2 := by
  cases s with
  | mk status marks trace =>
    cases status with
    | ready xs =>
      obtain ⟨n,count,size⟩ := ok
      exact open_valid trace count size
    | completed => exact ok
    | suspended x xs inner =>
      obtain ⟨n,count,size⟩ := ok
      cases inner with
      | cons v vs => exact ⟨n,count,size⟩
      | nil =>
        change marks = (between p.place n).enter at count
        have after : marks.leave p.place = between p.place (n+1) := by
          rw [count,round_end]
        exact open_valid _ after size

theorem invariant_pause {p : Code} {s : State} {x xs inner}
    (ok : Valid p s) (paused : s.status = .suspended x xs inner) :
    s.marks.i = s.marks.j + 1 ∧ s.marks.l = 0 ∧
      s.marks.k = (if p.place.guarded then s.marks.j else 0) ∧
      s.marks.i + xs.length = p.values.length := by
  rw [Valid,paused] at ok
  obtain ⟨n,counts,total⟩ := ok
  rw [counts]
  exact ⟨rfl,rfl,rfl,total⟩

theorem final_marks {p n s xs t}
    (run : drain p n s = some (xs,t)) (ok : Valid p s) :
    t.marks = expected p := by
  have inv : Valid p t := by
    induction n generalizing s xs with
    | zero => cases run
    | succ n ih =>
      rw [drain] at run
      cases step : resume p s with
      | mk result u =>
        rw [step] at run
        have next := preserved ok
        rw [step] at next
        cases result with
        | failed => cases run
        | done => cases run; exact next
        | item =>
          obtain ⟨⟨rest,z⟩,ran,eq⟩ := GeneratorMeta.unpack run
          cases eq
          exact ih ran next
  rw [Valid,(drained run).2.1] at inv
  exact inv

theorem exact_output {p n xs t} (run : drain p n p.start = some (xs,t)) :
    xs = emit p p.values ∧ t.marks = expected p ∧ resume p t = (.done,t) :=
  ⟨(drained run).1,final_marks run (initial p),(drained run).2.2⟩

end JsProof.Test262.ForOf.Suspend
