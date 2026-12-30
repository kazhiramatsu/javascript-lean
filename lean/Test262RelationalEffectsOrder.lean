import Test262RelationalEffectsConvert

/-!
Both > and ≤ compare the right primitive to the left after both conversions. Unordered remains false for either operator. This characterization covers all binary64 inputs and all four own-method combinations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationalEffects
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken booleanToken numberToken)
open Relational (Op)
open BinaryScript (primitiveLess)

abbrev Answer := Outcome Journal Bool

def evaluate (s : Trial) (op : Relational.Op) : Option Answer := do
  let (.normal left,h) ← s.readLeft s.initial | none
  let (.normal right,t) ← s.readRight h | none
  Relational.run (ops s) symbol primitiveLess op t left right

theorem evaluated (s : Trial) (op : Relational.Op) :
    evaluate s op = Relational.run (ops s) symbol primitiveLess op s.initial s.left s.right := by
  unfold evaluate
  rw [(reads s).1]
  dsimp only [Bind.bind,Option.bind]
  rw [(reads s).2]

theorem reduce (s : Trial) (op : Relational.Op) :
    evaluate s op = Relational.finish primitiveLess op s.final
      (.primitive s.first) (.primitive s.second) := by
  rw [evaluated,Relational.run,Conversion.Exotic.run_iff.mpr (conversions s).1]
  dsimp only [Compound.chain,Option.bind,Outcome.bind]
  rw [Conversion.Exotic.run_iff.mpr (conversions s).2]

structure Compares (s : Trial) (op : Relational.Op) (result : Bool) : Prop where
  left : s.readLeft s.initial = some (.normal s.left,s.initial)
  right : s.readRight s.initial = some (.normal s.right,s.initial)
  first : Relational.Read (ops s) symbol s.initial s.left (.normal (.primitive s.first),s.between)
  second : Relational.Read (ops s) symbol s.between s.right (.normal (.primitive s.second),s.final)
  comparison : Relational.finish primitiveLess op s.final
    (.primitive s.first) (.primitive s.second) = some (.normal result,s.final)
  order : Relational.Evaluates (ops s) symbol primitiveLess op s.initial s.left s.right
    (.normal result,s.final)

theorem evaluate_iff : evaluate s op = some (.normal b,h) ↔ h = s.final ∧ Compares s op b := by
  constructor
  · intro ok
    rw [reduce,Relational.finish] at ok
    have mapped : ∀ {less : Option (Objects.Completion (Option Bool))},
        less.map (fun v => (v.map op.accept,s.final)) = some (.normal b,h) → h = s.final := by
      intro less done
      cases less with
      | none => contradiction
      | some v => exact (congrArg Prod.snd (Option.some.inj done)).symm
    have eq := mapped ok
    subst h
    exact ⟨rfl,(reads s).1,(reads s).2,(conversions s).1,(conversions s).2,ok,
      .values (conversions s).1 (conversions s).2 ok⟩
  · rintro ⟨rfl,compared⟩
    rw [evaluated]
    exact Relational.run_iff.mpr compared.order

theorem Compares.unique (r : Compares s op a) (t : Compares s op b) : a = b :=
  Objects.Completion.normal.inj (congrArg Prod.fst
    (Option.some.inj (r.comparison.symm.trans t.comparison)))

theorem numeric (a b : Method) (x y : Number) :
    let s := Trial.marked a b (.number x) (.number y)
    Compares s .gt (x.gt y) ∧ Compares s .le (x.le y) := by
  intro s
  have left : Relational.Op.gt.accept (y.lessThan x) = x.gt y := by
    unfold Number.gt Number.lt
    cases y.lessThan x with
    | none => rfl
    | some b => cases b <;> rfl
  have right : Relational.Op.le.accept (y.lessThan x) = x.le y := by
    unfold Number.le
    cases y.lessThan x with
    | none => rfl
    | some b => cases b <;> rfl
  constructor
  · refine ((evaluate_iff (h := s.final)).mp ?_).2
    rw [reduce,← left]
    rfl
  · refine ((evaluate_iff (h := s.final)).mp ?_).2
    rw [reduce,← right]
    rfl

theorem nan_unordered (a b : Method) (x : Number) :
    let s := Trial.marked a b (.number .nan) (.number x)
    Compares s .gt false ∧ Compares s .le false := by
  have unordered : x.lessThan .nan = none :=
    (Number.lessThan_none _ _).mpr (.inr rfl)
  have h := numeric a b .nan x
  unfold Number.gt Number.lt Number.le at h
  rw [unordered] at h
  exact h

end JsProof.Test262.RelationalEffects
