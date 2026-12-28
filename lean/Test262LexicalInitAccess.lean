import Test262LexicalInitCell

/-!
A temporal fault is distinct from an unresolvable name even though both may expose the same intrinsic constructor. An uninitialized const also faults before the immutable-write check. An unresolved sloppy assignment could create a global and is outside this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalInit
open ForOf.Lexical (Atom)
open AsyncNamedScope (get strict_binding writable)

inductive Fault where
  | unresolvable
  | temporal (site : Site)
  | immutable (site : Site)
  deriving DecidableEq

inductive Access where
  | read
  | write (rhs : Atom)

abbrev Exit := Except Fault Atom
abbrev Outcome := Exit × Store

def access (strict : Bool) (env : Chain) (op : Access) (s : Store) : Option Outcome := do
  match get env with
  | none =>
    match op with
    | .read => pure (.error .unresolvable,s)
    | .write _ =>
      if strict then pure (.error .unresolvable,s) else none
  | some i =>
    let cell ← lookup i s
    match cell.slot with
    | .tdz => pure (.error (.temporal i),s)
    | .initialized v =>
      match op with
      | .read => pure (.ok v,s)
      | .write rhs =>
        let localCell : AsyncNamedScope.Cell Atom := ⟨v,!cell.fixed,cell.fixed⟩
        match ← AsyncNamedScope.assign strict rhs [some localCell] with
        | (.changed,[some next]) => pure (.ok rhs,initialized i false next.value s)
        | (.typeError,_) => pure (.error (.immutable i),s)
        | _ => none

variable {i : Site} {fixed : Bool} {s : Store} {env : Chain} {v : Atom}

theorem temporal (bound : get env = some i) (tdz : lookup i s = some ⟨fixed,.tdz⟩)
    (strict : Bool) (op : Access) :
    access strict env op s = some (.error (.temporal i),s) := by
  unfold access
  rw [bound]
  dsimp only
  rw [tdz]
  rfl

theorem ready (bound : get env = some i)
    (ok : lookup i s = some ⟨fixed,.initialized v⟩) (strict : Bool) :
    access strict env .read s = some (.ok v,s) := by
  unfold access
  rw [bound]
  dsimp only
  rw [ok];rfl

theorem set_const (bound : get env = some i)
    (ok : lookup i s = some ⟨true,.initialized v⟩) (strict : Bool) (rhs : Atom) :
    access strict env (.write rhs) s = some (.error (.immutable i),s) := by
  unfold access
  rw [bound]
  dsimp only
  rw [ok]
  cases strict <;> rfl

theorem set_let (bound : get env = some i)
    (ok : lookup i s = some ⟨false,.initialized v⟩) (strict : Bool) (rhs : Atom) :
    access strict env (.write rhs) s = some (.ok rhs,initialized i false rhs s) := by
  unfold access
  rw [bound]
  dsimp only
  rw [ok];rfl

theorem newly_bound (depth site fixed parent strict op s) :
    let before := reserve site fixed s
    access strict (through depth (bind site fixed parent)) op before =
      some (.error (.temporal site),before) :=
  temporal (found ..) (reserved ..) strict op

theorem retained (depth site fixed parent strict v s) :
    let captured := through depth (bind site fixed parent)
    let before := reserve site fixed s
    let after := initialized site fixed v before
    access strict captured .read before = some (.error (.temporal site),before) ∧
    install site v before = some after ∧
    access strict captured .read after = some (.ok v,after) :=
  ⟨newly_bound ..,(once site fixed v v s).1,ready (found ..) (own ..) _⟩

theorem outer_unchanged {j : Site} (diff : i ≠ j) (fixed : Bool)
    (v : Atom) (s : Store) :
    lookup j (initialized i fixed v (reserve i fixed s)) = lookup j s := by
  unfold initialized reserve
  rw [other (Ne.symm diff),other (Ne.symm diff)]

end JsProof.Test262.LexicalInit
