import Test262ForOfValuesGenerator

/-!
A user next method changes a captured counter before constructing
the done field. Its final increment is visible in the closure but
the corresponding value does not enter the loop body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sequence
structure Counter where
  cursor : Nat := 0
  observed : List Scalar := []

def Counter.bump (s : Counter) (delta : Nat) : Counter :=
  { s with cursor := s.cursor+delta }

def Counter.emit (s : Counter) (x : Scalar) : Counter :=
  { s with observed := s.observed ++ [x] }

def custom (delta limit : Nat) : Engine Counter where
  pull s :=
    let t := s.bump delta
    (if t.cursor = limit then .done else .item (.num t.cursor),t)
  body x s := (.normal (some (.num s.observed.length)),s.emit x)
  cleanup := ⟨fun s => (.absent,s),fun s => (.primitive,s)⟩

def advance (s : Counter) (delta : Nat) :=
  (s.bump delta).emit (.num (s.cursor+delta))

theorem atLimit (s : Counter) (delta limit : Nat) (v : Scalar)
    (reached : s.cursor+delta = limit) :
    (custom delta limit).step [] v s =
      .halt ⟨.exhausted,.normal (some v),s.bump delta⟩ := by
  dsimp only [Engine.step,custom]
  rw [ite_eq_left (show (s.bump delta).cursor = limit from reached)]

theorem notYet (s : Counter) (delta limit : Nat) (v : Scalar)
    (earlier : s.cursor+delta ≠ limit) :
    (custom delta limit).step [] v s =
      .more (.num s.observed.length) (advance s delta) := by
  dsimp only [Engine.step,custom]
  rw [ite_eq_right (show (s.bump delta).cursor ≠ limit from earlier)]
  rfl

theorem custom_effects {s delta limit k v r}
    (run : Execution (custom delta limit) [] k v s r) :
    r.why = .exhausted ∧ r.state.cursor = limit ∧
    r.state.cursor = s.cursor + k * delta ∧
    r.state.observed.length + 1 = s.observed.length + k := by
  induction run with
  | @halt v s r done =>
    by_cases hit : s.cursor + delta = limit
    · rw [atLimit _ _ _ _ hit] at done
      cases done
      rw [Nat.one_mul]
      exact ⟨rfl,hit,rfl,rfl⟩
    · rw [notYet _ _ _ _ hit] at done
      cases done
  | @more v s w t k r step _ ih =>
    by_cases hit : s.cursor + delta = limit
    · rw [atLimit _ _ _ _ hit] at step
      cases step
    · rw [notYet _ _ _ _ hit] at step
      cases step
      obtain ⟨why,finished,pos,n⟩ := ih
      refine ⟨why,finished,?_,?_⟩
      · dsimp only [advance,Counter.emit,Counter.bump] at pos
        rw [pos,Nat.succ_mul,Nat.add_assoc,Nat.add_comm delta]
      · dsimp only [advance,Counter.emit,Counter.bump] at n
        rw [List.length_append] at n
        rw [n,Nat.add_assoc]
        rw [List.length_cons,List.length_nil,Nat.add_comm 1]

def generic (delta limit count : Nat) : Option (List Scalar) := do
  let out ← pump (custom delta limit) [] (count+1) .undef {}
  pure out.state.observed

theorem generic_count {delta limit n xs}
    (ok : generic delta limit n = some xs) (agrees : xs.length = n) :
    limit = (n+1) * delta ∧
    ∃ r, Execution (custom delta limit) [] (n+1) .undef {} r ∧
      r.state.cursor = limit ∧ r.state.observed = xs := by
  obtain ⟨r,run,h⟩ := GeneratorMeta.unpack ok
  cases h
  obtain ⟨k,_,executed⟩ := sound run
  obtain ⟨_,seen,pos,count⟩ := custom_effects executed
  change r.state.observed.length + 1 = 0+k at count
  rw [agrees,Nat.zero_add] at count
  subst k
  change r.state.cursor = 0 + _ at pos
  rw [Nat.zero_add] at pos
  exact ⟨seen.symm.trans pos,r,executed,seen,rfl⟩

end JsProof.Test262.ForOf.Sequence
