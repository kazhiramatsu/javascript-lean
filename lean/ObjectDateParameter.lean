import ObjectDateArgument
import ObjectDateStop

/-! The abrupt prefix of Date.UTC and of construction with arguments.
Only the one-value constructor uses the default hint and Date-slot
bypass. Numeric positions are visited even after non-finite values.
This operation returns only user throws, before calendar arithmetic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates.Parameter
open Conversion
variable {S : Type}

inductive Site where
  | utc | create
  deriving Lean.ToExpr

def coerce (ops : Operations S) (sym : SymbolId) : Coerce S := fun v w =>
  (Exotic.run ops sym w.heap (some .number) v).bind fun (c,t) =>
  let u := {w with heap := t}
  match c with
  | .normal x => numeric x u
  | .throwValue e => some (.throwValue e,u)
  | .typeError => some (.typeError,u)

def single : Site → List Value → Option Value
  | .create,[x] => some x
  | _,_ => none

def caught {α : Type} : Option (Outcome S α) → Option (Outcome S Value)
  | some (.throwValue e,t) => some (.throwValue e,t)
  | _ => none

def early (ops : Operations S) (sym : SymbolId) (w : World S)
    (site : Site) (args : List Value) : Option (Outcome S Value) :=
  match single site args with
  | some v => caught (Argument.run ops sym w v)
  | none => caught ((convert (coerce ops sym) (args.take 7) w).map (fun r => (r.1,r.2.heap)))

inductive Raised (ops : Operations S) (sym : SymbolId) (w : World S) (site : Site)
    (args : List Value) : Value → Heap S → Prop where
  | one : single site args = some v →
    Argument.Steps ops sym w v (.throwValue e,t) → Raised ops sym w site args e t
  | fields : single site args = none →
    Converts (coerce ops sym) (args.take 7) w (.throwValue e) t →
    Raised ops sym w site args e t.heap

variable {ops : Operations S} {sym : SymbolId} {w : World S} {t : Heap S}
  {site : Site} {args : List Value} {e : Value}

theorem raised_iff :
    early ops sym w site args = some (.throwValue e,t) ↔ Raised ops sym w site args e t := by
  constructor
  · intro ok
    unfold early at ok
    cases one : single site args with
    | some v =>
      rw [one] at ok
      change caught (Argument.run ops sym w v) = _ at ok
      cases run : Argument.run ops sym w v with
      | none => rw [run] at ok;cases ok
      | some r =>
        obtain ⟨c,u⟩ := r
        rw [run] at ok
        cases c <;> cases ok
        exact .one one (Argument.run_iff.mp run)
    | none =>
      rw [one] at ok
      cases run : convert (coerce ops sym) (args.take 7) w with
      | none => rw [run] at ok;cases ok
      | some r =>
        obtain ⟨c,u⟩ := r
        rw [run] at ok
        cases c <;> cases ok
        exact .fields one (converted run)
  · intro done
    cases done with
    | one yes run => simp only [early,yes,Argument.run_iff.mpr run,caught]
    | fields no run => rw [early,no,run.eval];rfl

theorem unique (left : Raised ops sym w site args e t)
    (right : Raised ops sym w site args x u) : e = x ∧ t = u := by
  have eq := (raised_iff.mpr left).symm.trans (raised_iff.mpr right)
  cases eq
  exact ⟨rfl,rfl⟩

theorem one (plain : w.slot v = none)
    (thrown : Exotic.Converts ops sym w.heap none v (.throwValue e,t)) :
    Raised ops sym w .create [v] e t :=
  .one rfl (.other plain (.raised thrown))

theorem fields {xs : List Value} {ys : List Epoch} {u : World S}
    (notOne : single site (xs ++ [v]) = none) (used : (xs ++ [v]).length ≤ 7)
    (before : Converts (coerce ops sym) xs w (.normal ys) u)
    (thrown : Exotic.Converts ops sym u.heap (some .number) v (.throwValue e,t)) :
    Raised ops sym w site (xs ++ [v]) e t := by
  have last : coerce ops sym v u = some (.throwValue e,{u with heap := t}) := by
    rw [coerce,Exotic.run_iff.mpr thrown]
    rfl
  refine .fields (t:={u with heap := t}) notOne ?_
  rw [List.take_of_length_le used]
  exact before.thenThrow last []

end JsProof.Objects.Dates.Parameter
