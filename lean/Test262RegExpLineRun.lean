import Test262RegExpLineRealm

/-! A direct eval at the beginning of a Script cannot treat the
initial slash as division. The lexical impossibility precedes any
property access or evaluation inside the generated text. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLine
open Objects
open Objects.RegExpLine (classify classified Raised Rejected evaluate)
open Values (Text)
open RegExpInvalid (syntaxPrototype)

structure Program where
  input : Text
  route : Route
  deriving Lean.ToExpr

def check (p : Program) :=
  Strings.allowed p.input && (classify p.input).isSome && caught p.route

structure Verified (p : Program) : Prop where
  valid : Text.Representable p.input
  lookup : Prepared p.route ∧ evalName.Read (before p.route)
  invalid : ∃ m c, Rejected p.input m c
  failure : ∀ allow : Text → Bool, allow p.input = true →
    Raised allow p.input syntaxPrototype (before p.route) (error p.route).1 (error p.route).2
  checked : Observed p.route

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨left,handler⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,found⟩ := Bool.and_eq_true_iff.mp left
  cases verdict : classify p.input with
  | none => rw [verdict] at found;cases found
  | some pair =>
    obtain ⟨m,c⟩ := pair
    have bad := classified verdict
    have reason : ∃ n x, Rejected p.input n x := ⟨m,c,bad⟩
    let h := before p.route
    let f := RegExpFault.fault syntaxPrototype
    exact ⟨Strings.allowed_iff.mp valid,prepared _,reason,
      fun _ policy => ⟨policy,reason,rfl,h.allocate_fresh f,h.node_allocate f,
        fun _ _ prior => Heap.allocate_preserves prior f,rfl⟩,observed handler⟩

theorem Verified.skipped (ok : Verified p) (policy : allow p.input = true)
    (later : Objects.Value → StringScripts.World → Option (Outcome StringScripts.State Objects.Value)) :
    Outcome.after (evaluate allow p.input syntaxPrototype (before p.route)) later =
      some (.throwValue (.object (error p.route).1),(error p.route).2) :=
  (ok.failure allow policy).skips later

end JsProof.Test262.RegExpLine
