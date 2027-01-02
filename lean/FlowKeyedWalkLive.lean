import FlowKeyedWalkCursor

/-!
VM traversal of a live table with an arbitrary effectful callback.
The complete state and the entry log are retained for both ordinary
and exceptional exits. The final empty scan consumes one step only
when control reaches it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedWalk
open Objects Flow.Linear
open Keyed (Entry Table Cursor Scan Advanced History)
open KeyedGate (Trace)
variable {S E : Type} {s t : S} {xs : Table} {c : Cursor} {scan : Scan}
  {i fuel : Nat} {read : S → Option Table} {callback : Keyed.Callback S E}
  {r : History S E}


abbrev Handler (S E : Type) := Entry → Code S (Option E)
abbrev Result (E : Type) := List Entry × Option E

def Models (body : Handler S E) (callback : Keyed.Callback S E) :=
  ∀ entry s, effect (body entry) s = callback s entry

def unpack (r : History S E) : Result E × S := ((r.log,r.error),r.state)

def walk (read : S → Option Table) (body : Handler S E) : Nat → Nat → Code S (Result E)
  | 0,_ => .blocked "collection traversal budget exhausted"
  | n+1,i => .read fun s =>
    fetch (read s) fun xs =>
    (advance xs (.openAt i)).bind fun
      | .done => .done ([],none)
      | .yield e j => (body e).bind fun
        | some err => .done ([e],some err)
        | none => (walk read body n j).bind fun (log,err) => .done (e::log,err)

variable {body : Handler S E}

theorem walk_eq (valid : Models body callback) (read : S → Option Table)
    (fuel i : Nat) (s : S) :
    effect (walk read body fuel i) s = (Keyed.walk read callback s i fuel).map unpack := by
  induction fuel generalizing s i with
  | zero => rfl
  | succ n ih =>
    rw [walk,effect,Flow.Linear.lookup,Keyed.walk]
    cases read s with
    | none => rfl
    | some xs =>
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,advance_eq]
      cases Keyed.advance xs (.openAt i) with
      | done => rfl
      | yield e j =>
        dsimp only [Bind.bind,Option.bind]
        rw [Flow.Linear.sequence,valid]
        cases callback s e with
        | none => rfl
        | some result =>
          rcases result with ⟨err,t⟩
          cases err with
          | some => rfl
          | none =>
            dsimp only [Bind.bind,Option.bind]
            rw [Flow.Linear.sequence,ih]
            cases Keyed.walk read callback t j n <;> rfl

theorem walk_iff (valid : Models body callback) :
    Trace (walk read body fuel i) s (r.log,r.error) r.state ↔
    Keyed.ForEach read callback s i r ∧ r.cost ≤ fuel := by
  rw [Trace,trace_iff,walk_eq valid,← Keyed.walk_iff]
  cases Keyed.walk read callback s i fuel with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩
  | some q =>
    cases q;cases r
    constructor <;> intro eq <;> cases eq <;> rfl

theorem unbounded (valid : Models body callback) :
    (∃ n, Trace (walk read body n i) s (r.log,r.error) r.state) ↔
      Keyed.ForEach read callback s i r := by
  constructor
  · rintro ⟨_,ran⟩;exact ((walk_iff valid).mp ran).1
  · intro ran;exact ⟨r.cost,(walk_iff valid).mpr ⟨ran,Nat.le_refl _⟩⟩

theorem stable (valid : Models body callback)
    (ran : Trace (walk read body fuel i) s (r.log,r.error) r.state)
    (ok : r.error = none) (initial : read s = some xs)
    (same : ∀ a b e, Trace (body e) a none b → read b = read a) :
    Keyed.Visits xs (.openAt i) r.log := by
  apply ((walk_iff valid).mp ran).1.unchanged ok initial
  intro a b e hit;apply same a b e
  rw [Trace,trace_iff,valid];exact hit

theorem abrupt {entry : Entry} {j : Nat} {err : E}
    (loaded : read s = some xs)
    (live : Advanced xs (.openAt i) (.yield entry j))
    (thrown : Trace (body entry) s (some err) t) :
    Trace (walk read body (fuel+1) i) s ([entry],some err) t := by
  rw [Trace,trace_iff,walk,effect,Flow.Linear.lookup,loaded]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,advance_eq,Keyed.advance_iff.mpr live]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,trace_iff.mp thrown];rfl

end JsProof.Test262.KeyedWalk
