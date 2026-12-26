import ValueSource
import ValueModel

/-!
Connect declarations recovered from source to the machine and control
abstraction. The bound on source bytes is sufficient for every literal to
denote a representable ECMAScript string. Properties requiring prototype
inspection remain explicit in both executions.
-/

set_option backward.match.sparseCases false

namespace JsProof.Values.Source

theorem BoundedWith.supported {limit : Nat} {e : Tree Atom}
    (h : BoundedWith (fun u => Text.Valid u ∧ u.length ≤ limit) e)
    (small : limit ≤ 9007199254740991) : e.all Atom.supported = true := by
  induction e with
  | leaf a =>
    cases a with
    | lit v =>
      cases v with
      | text units =>
        change Text.Valid units ∧ units.length ≤ limit at h
        exact (Datum.wellFormed_iff (.text units)).mpr ⟨h.1, Nat.le_trans h.2 small⟩
      | _ => rfl
    | unit _ i | longer i => exact decide_eq_true (show i < 8 from h)
    | _ => rfl
  | neg _ ih => exact ih h
  | bin _ _ _ left right =>
    rw [Tree.all, Bool.and_eq_true]
    exact ⟨left h.1, right h.2⟩
  | cond _ _ _ test yes no =>
    rw [Tree.all, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨test h.1, yes h.2.1⟩, no h.2.2⟩

theorem parseAll_supported {s ds d} (parsed : parseAll s = .ok ds)
    (small : s.utf8ByteSize ≤ 9007199254740991) (mem : d ∈ ds) :
    d.body.all Atom.supported = true :=
  ((parseAll_sound parsed).literals mem).supported small

theorem parseAll_exec {s ds d} (parsed : parseAll s = .ok ds)
    (small : s.utf8ByteSize ≤ 9007199254740991) (mem : d ∈ ds)
    (x : Datum) (o : Output Datum) :
    Exec (concrete x) d.body o ↔
      ((symbolic x.shape).eval d.body).map (Projection.apply x) = o :=
  exec_exact x (parseAll_supported parsed small mem) o

theorem parseAll_isolated {s ds d} (parsed : parseAll s = .ok ds)
    (small : s.utf8ByteSize ≤ 9007199254740991) (mem : d ∈ ds)
    (x : Datum) :
    ((concrete x).eval d.body).isolated = ((symbolic x.shape).eval d.body).isolated :=
  isolated_exact x (parseAll_supported parsed small mem)

end JsProof.Values.Source
