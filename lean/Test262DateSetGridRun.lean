import Test262DateSetGridInvoke
import Test262NumberText

/-!
A counted product of independent setter tests. The outer index visits
all supplied positions. The inner loop starts with a fresh Date for each
value. Eager diagnostic strings use the same slice as the call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DateSetGrid
open Objects Objects.Dates Objects.Dates.NonFinite
open Values (Number Text)

structure Message where
  expected : Number
  before : Text
  separator : Text
  after : Text
  deriving Repr, Lean.ToExpr

structure Program where
  fields : Option (List Nat)
  replacements : List Bad
  initial : Dates.Input
  method : Method
  result : Message
  slot : Message
  deriving Repr, Lean.ToExpr

def label : Bad → Text
  | .nan => [78,97,78]
  | .positive => [73,110,102,105,110,105,116,121]
  | .negative => [45,73,110,102,105,110,105,116,121]

def join (sep : Text) (b : Bad) : List Nat → Text
  | [] => label b
  | x :: xs => NumberText.digits x ++ sep ++ join sep b xs

def Message.render (d : Message) (xs : List Nat) (b : Bad) : Text :=
  d.before ++ join d.separator b xs ++ d.after

def Message.passes (d : Message) (xs : List Nat) (b : Bad) : Bool :=
  decide ((d.render xs b).length ≤ 9007199254740991) && Number.nan.sameValue d.expected

def rowOK (p : Program) (xs : List Nat) (over : Option Nat) :=
  shape xs over && fits p.method xs && p.replacements.all fun b =>
    p.result.passes xs b && p.slot.passes xs b

def rowsOK (p : Program) : List Nat → List Nat → Bool
  | _,[] => true
  | xs,y :: ys => rowOK p xs (some y) && rowsOK p (xs ++ [y]) ys

def runs (p : Program) :=
  match p.fields with
  | none => rowOK p [] none
  | some xs => !xs.isEmpty && rowsOK p [] xs

def check (p : Program) : Bool :=
  match p.initial.eval with
  | some (.finite n) => (decompose n).isSome && p.method.setter &&
    !p.replacements.isEmpty && runs p
  | _ => false

def Observed (d : Message) (xs : List Nat) (b : Bad) :=
  (d.render xs b).length ≤ 9007199254740991 ∧ Number.nan.sameValue d.expected = true

inductive Columns (p : Program) (xs : List Nat) (over : Option Nat) :
    List Bad → W → W → Prop where
  | done : Columns p xs over [] w w
  | next : Applied p.initial p.method xs over b w u →
    Observed p.result xs b → Observed p.slot xs b →
    Columns p xs over bs u t → Columns p xs over (b :: bs) w t

inductive Rows (p : Program) : List Nat → List Nat → W → W → Prop where
  | done : Rows p xs [] w w
  | next : p.fields = some (xs ++ y :: ys) →
    (xs ++ y :: ys).take (xs.length+1) = xs ++ [y] →
    Columns p xs (some y) p.replacements w u →
    Rows p (xs ++ [y]) ys u t → Rows p xs (y :: ys) w t

def Verified (p : Program) :=
  ∃ t, Available p.method t ∧ p.replacements.isEmpty = false ∧
    match p.fields with
    | none => Columns p [] none p.replacements start t
    | some xs => xs.isEmpty = false ∧ Rows p [] xs start t

variable {p : Program} {w : W} {xs ys : List Nat} {over : Option Nat}
    {n : Int} {fields : Parts}

theorem observed {d : Message} {b : Bad} (ok : d.passes xs b = true) :
    Observed d xs b := by
  rw [Message.passes,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok

theorem columns (a : Available p.method w) (init : p.initial.eval = some (.finite n))
    (parts : decompose n = some fields) (ok : rowOK p xs over = true) :
    ∃ t, Available p.method t ∧ Columns p xs over p.replacements w t := by
  rw [rowOK,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨small,good⟩,assertions⟩ := ok
  generalize p.replacements = bs at assertions ⊢
  induction bs generalizing w with
  | nil => exact ⟨_,a,.done⟩
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at assertions
    obtain ⟨u,run,ready⟩ := applied a b init parts small good
    obtain ⟨t,final,next⟩ := ih ready assertions.2
    exact ⟨t,final,.next run (observed assertions.1.1) (observed assertions.1.2) next⟩

theorem sliced (xs : List Nat) (y : Nat) (ys : List Nat) :
    (xs ++ y :: ys).take (xs.length+1) = xs ++ [y] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem rows (a : Available p.method w) (init : p.initial.eval = some (.finite n))
    (parts : decompose n = some fields) (source : p.fields = some (xs ++ ys))
    (ok : rowsOK p xs ys = true) :
    ∃ t, Available p.method t ∧ Rows p xs ys w t := by
  induction ys generalizing xs w with
  | nil => exact ⟨_,a,.done⟩
  | cons y ys ih =>
    rw [rowsOK,Bool.and_eq_true] at ok
    obtain ⟨u,ready,run⟩ := columns a init parts ok.1
    have shifted : p.fields = some ((xs ++ [y]) ++ ys) := by
      rw [List.append_assoc]; exact source
    obtain ⟨t,final,next⟩ := ih (xs := xs ++ [y]) ready shifted ok.2
    exact ⟨t,final,.next source (sliced xs y ys) run next⟩

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases init : p.initial.eval with
  | none => rw [init] at ok; cases ok
  | some e =>
    rw [init] at ok
    cases e with
    | invalid => cases ok
    | finite n =>
      dsimp only at ok
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
      obtain ⟨⟨⟨good,enabled⟩,nonempty⟩,accepted⟩ := ok
      cases parts : decompose n with
      | none => rw [parts] at good; cases good
      | some fields =>
        unfold runs at accepted
        cases more : p.fields with
        | none =>
          rw [more] at accepted
          obtain ⟨t,ready,run⟩ := columns (p := p) (xs := []) (over := none)
            (available enabled) init parts accepted
          exact ⟨t,ready,nonempty,by rw [more]; exact run⟩
        | some xs =>
          rw [more] at accepted
          change (!xs.isEmpty && rowsOK p [] xs) = true at accepted
          rw [Bool.and_eq_true,Bool.not_eq_true'] at accepted
          obtain ⟨t,ready,run⟩ := rows (p := p) (xs := []) (ys := xs)
            (available enabled) init parts more accepted.2
          exact ⟨t,ready,nonempty,by rw [more]; exact ⟨accepted.1,run⟩⟩

end JsProof.Test262.DateSetGrid
