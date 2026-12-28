import ObjectTemporalStrings

/-!
A successful fragment of TemporalDurationString with all seven units,
unsigned integer components and fractional seconds. Each part consumes
a nonempty decimal run and its own designator. Allowing up to nine
digits per field keeps the parsed integers exact in binary64.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.FullDuration
open Values (Text)
open ISO (digits fraction decimal)

def more (endMark : Nat) : Nat → Nat → ISO.Reader Nat
  | 0,_,_ => none
  | _+1,_,[] => none
  | fuel+1,n,u::us => if u = endMark then some (n,us) else
    if decimal u then more endMark fuel (10*n + (u-48)) us else none

def component (endMark : Nat) (xs : Text) : Option (Nat × Text) := do
  let (n,rest) ← digits 1 0 xs
  more endMark 9 n rest

def build (y m w d h min sec sub : Nat) : Duration :=
  ⟨y,m,w,d,h,min,sec,sub/1000000,sub/1000%1000,sub%1000⟩

def fields : Text → Option Duration
  | 80::us => do
    let (y,t) ← component 89 us
    let (m,t) ← component 77 t
    let (w,t) ← component 87 t
    let (d,84::t) ← component 68 t | none
    let (h,t) ← component 72 t
    let (min,t) ← component 77 t
    let (sec,t) ← component 46 t
    let (sub,[83]) ← fraction (46::t) | none
    return build y m w d h min sec sub
  | _ => none

def parse (s : Text) : Option Duration :=
  match fields s with
  | some d => if d.valid then some d else none
  | none => none

theorem fraction_exact (y m w d h min sec sub : Nat) (small : sub < 1000000000) :
    let x := build y m w d h min sec sub
    x.milliseconds * 1000000 + x.microseconds * 1000 + x.nanoseconds = sub ∧
    x.milliseconds < 1000 ∧ x.microseconds < 1000 ∧ x.nanoseconds < 1000 := by
  dsimp [build]
  have split : sub / 1000000 * 1000000 + sub / 1000 % 1000 * 1000 + sub % 1000 = sub := by
    change sub / (1000 * 1000) * (1000 * 1000) + _ + _ = _
    rw [← Nat.div_div_eq_div_mul,← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod',Nat.div_add_mod']
  refine ⟨?_,Int.ofNat_lt.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr small),
    Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide)),Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))⟩
  have cast := congrArg (fun n : Nat => (n : Int)) split
  simp only [Int.natCast_add,Int.natCast_mul] at cast
  exact cast

theorem valid {s x} (ok : parse s = some x) : x.valid = true := by
  unfold parse at ok
  split at ok
  · split at ok
    · cases ok
      assumption
    · cases ok
  · cases ok

end JsProof.Objects.Temporal.FullDuration
