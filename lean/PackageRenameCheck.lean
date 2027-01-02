import PackageRenameSyntax

/-!
A finite check for a one-to-one renaming. The graph check covers both
programs, in any declaration order. Its smaller counterpart permits unused
functions outside the table but checks every listed body and all its calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackageRename

private def matchesRow (names : Table) (p q : Program) (row : String × String) : Bool :=
  match lookup p row.1, lookup q row.2 with
  | some f, some g => sameFunction names f g
  | _, _ => false

def checkLinks (names : Table) (p q : Program) : Bool :=
  decide (names ≠ []) &&
  decide (names.map Prod.fst).Nodup && decide (names.map Prod.snd).Nodup &&
  names.all (matchesRow names p q)

def check (names : Table) (p q : Program) : Bool :=
  checkLinks names p q &&
  (decide (p.map (·.name)).Nodup && decide (q.map (·.name)).Nodup) &&
  (p.all (fun f => names.any (fun row => decide (row.1 = f.name))) &&
   q.all (fun g => names.any (fun row => decide (row.2 = g.name))))

private theorem each {xs : List α} {test : α → Bool} (ok : xs.all test = true)
    {x} (member : x ∈ xs) : test x = true := by
  induction xs with
  | nil => cases member
  | cons a xs ih =>
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ ok)
    rcases List.mem_cons.mp member with rfl | tail
    · exact here
    · exact ih rest tail

private theorem witness {xs : List α} {test : α → Bool} (ok : xs.any test = true) :
    ∃ x ∈ xs, test x = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.any_cons] at ok
    cases h : test a with
    | true => exact ⟨a, .head _, h⟩
    | false =>
      rw [h] at ok
      obtain ⟨x, mem, good⟩ := ih ok
      exact ⟨x, .tail _ mem, good⟩

variable {names : Table} {p q : Program} {x y : String} {f g : Function}

private theorem lookup_member (row : names.lookup x = some y) : (x,y) ∈ names := by
  induction names with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨k,v⟩ := a
    rw [List.lookup_cons] at row
    cases h : x == k with
    | false => rw [h] at row; exact .tail _ (ih row)
    | true =>
      rw [h] at row
      cases (of_decide_eq_true h : x = k)
      cases Option.some.inj row
      exact .head _

theorem row_checked (ok : checkLinks names p q = true) (mem : (x,y) ∈ names) :
    ∃ f g, lookup p x = some f ∧ lookup q y = some g ∧ Functions names f g := by
  have bodies := each (Bool.and_eq_true_iff.mp ok).2 mem
  change (match lookup p x, lookup q y with
    | some a, some b => sameFunction names a b
    | _, _ => false) = true at bodies
  cases left : lookup p x <;> cases right : lookup q y <;>
    rw [left, right] at bodies <;> try contradiction
  exact ⟨_, _, rfl, rfl, function bodies⟩

theorem links_checked (ok : checkLinks names p q = true) : Links names p q :=
  fun row => row_checked ok (lookup_member row)

/-- Besides the local simulation hypothesis, a full check excludes hidden
duplicate declarations and supplies a match for each lookup on either side. -/
structure Checked (names : Table) (p q : Program) : Prop where
  links : Links names p q
  nonempty : names ≠ []
  sources : (names.map Prod.fst).Nodup
  targets : (names.map Prod.snd).Nodup
  original : (p.map (·.name)).Nodup
  bundle : (q.map (·.name)).Nodup
  left : ∀ {x f}, lookup p x = some f →
    ∃ y g, names.lookup x = some y ∧ lookup q y = some g ∧ Functions names f g
  right : ∀ {y g}, lookup q y = some g →
    ∃ x f, names.lookup x = some y ∧ lookup p x = some f ∧ Functions names f g

private theorem lookup_name (found : lookup p x = some f) : f.name = x :=
  of_decide_eq_true (List.find?_some (p := fun a : Function => a.name == x) found)

theorem checked (ok : check names p q = true) : Checked names p q := by
  obtain ⟨head, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨links, uniq⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp uniq
  obtain ⟨original, bundle⟩ := Bool.and_eq_true_iff.mp covered
  obtain ⟨keys, targets⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp links).1
  obtain ⟨nonempty, sources⟩ := Bool.and_eq_true_iff.mp keys
  refine ⟨links_checked links, of_decide_eq_true nonempty, of_decide_eq_true sources,
    of_decide_eq_true targets, of_decide_eq_true u, of_decide_eq_true v, ?_, ?_⟩
  · intro x f found
    obtain ⟨⟨a, b⟩, mem, eq⟩ := witness (each original (List.mem_of_find?_eq_some found))
    have ax : a = x := (of_decide_eq_true eq : a = f.name).trans (lookup_name found)
    subst a
    obtain ⟨f', g, left, right, same⟩ := row_checked links mem
    cases Option.some.inj (left.symm.trans found)
    exact ⟨b, g, lookup_name left ▸ lookup_name right ▸ same.name, right, same⟩
  · intro y g found
    obtain ⟨⟨a, b⟩, mem, eq⟩ := witness (each bundle (List.mem_of_find?_eq_some found))
    have by' : b = y := (of_decide_eq_true eq : b = g.name).trans (lookup_name found)
    subst b
    obtain ⟨f, g', left, right, same⟩ := row_checked links mem
    cases Option.some.inj (right.symm.trans found)
    exact ⟨a, f, lookup_name left ▸ lookup_name right ▸ same.name, left, same⟩

end JsProof.PackageRename
