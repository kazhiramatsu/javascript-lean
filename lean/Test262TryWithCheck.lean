import Test262TryWithFinally

/-!
Each member check is an ordinary receiver-preserving [[Get]]. The three handler comparisons and four direct property checks are represented at their respective intermediate heaps. The last outer catch receives the original inner throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryWith
open ThrowAlias (World str field invoke)
open JsProof.Values (Text)
open GeneratorMeta (unpack repack)

def verifies (s : World) (x : String) (v : Text) :=
  match Objects.get invoke s 1 (field x) (.object 1) 1 with
  | some (.normal actual,_) => decide (actual = str v)
  | _ => false

def Verified (s : World) (x : String) (v : Text) :=
  ∃ t, Objects.Get invoke s 1 (field x) (.object 1) 1 (.normal (str v),t)

theorem verifies_iff {s x v} : verifies s x v = true ↔ Verified s x v := by
  constructor
  · intro ok
    unfold verifies at ok
    split at ok
    · rename_i a t hit
      rw [of_decide_eq_true ok] at hit
      exact ⟨_,Objects.get_iff.mpr hit⟩
    · cases ok
  · rintro ⟨_,hit⟩
    rw [verifies,Objects.get_iff.mp hit]
    exact decide_eq_true rfl

structure Program where
  literal : Literal
  first : Trial
  second : Trial
  nextP1 : Text
  third : Trial
  thenP1 : Text
  thenP2 : Text
  before : Text
  cleanup : Text
  finalP1 : Text
  deriving Lean.ToExpr

def run (p : Program) : Option World := do
  let a ← p.first.run p.literal.initial
  let b ← p.second.run a
  guard (verifies b "p1" p.nextP1)
  let c ← p.third.run b
  guard (verifies c "p1" p.thenP1)
  guard (verifies c "p2" p.thenP2)
  let t ← outer p.before p.cleanup c
  guard (verifies t "p1" p.finalP1)
  pure t

def Executed (p : Program) (t : World) : Prop :=
  ∃ a b c, p.first.Changes p.literal.initial a ∧ p.second.Changes a b ∧
    Verified b "p1" p.nextP1 ∧ p.third.Changes b c ∧ Verified c "p1" p.thenP1 ∧
    Verified c "p2" p.thenP2 ∧ Relayed p.before p.cleanup c t ∧ Verified t "p1" p.finalP1

theorem changed {p : Trial} {s t} : p.run s = some t ↔ p.Changes s t :=
  run_iff.trans changes_iff

theorem ask {s x v} (hit : Verified s x v) : guard (verifies s x v = true) = some () := by
  rw [verifies_iff.mpr hit];rfl

theorem executed_iff {p t} : run p = some t ↔ Executed p t := by
  constructor
  · intro ok
    obtain ⟨a,first,ok⟩ := unpack ok
    obtain ⟨b,second,ok⟩ := unpack ok
    obtain ⟨_,one,ok⟩ := unpack ok
    obtain ⟨c,third,ok⟩ := unpack ok
    obtain ⟨_,two,ok⟩ := unpack ok
    obtain ⟨_,three,ok⟩ := unpack ok
    obtain ⟨_,last,ok⟩ := unpack ok
    obtain ⟨_,four,ok⟩ := unpack ok
    cases ok
    exact ⟨a,b,c,changed.mp first,changed.mp second,verifies_iff.mp (GeneratorMeta.guarded one),
      changed.mp third,verifies_iff.mp (GeneratorMeta.guarded two),
      verifies_iff.mp (GeneratorMeta.guarded three),outer_iff.mp last,
      verifies_iff.mp (GeneratorMeta.guarded four)⟩
  · rintro ⟨_,_,_,first,second,one,third,two,three,last,four⟩
    exact repack (changed.mpr first) (repack (changed.mpr second) (repack (ask one)
      (repack (changed.mpr third) (repack (ask two) (repack (ask three)
        (repack (outer_iff.mpr last) (repack (ask four) rfl)))))))

def check (p : Program) := (run p).isSome
def Observed (p : Program) := ∃ t, Executed p t

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    cases h : run p with
    | none => rw [check,h] at ok;cases ok
    | some t => exact ⟨_,executed_iff.mp h⟩
  · rintro ⟨_,hit⟩
    rw [check,executed_iff.mpr hit];rfl

end JsProof.Test262.TryWith
