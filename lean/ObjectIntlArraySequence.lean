import ObjectIntlArrayCases

/-!
The assertion sequence operates on the reserved dense value and the
new or successively updated options objects. See ObjectIntlRequired
for the separate prefix of TypeError assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Vector
open Values (Text)

def valid (x : Getter) (vs : List Value) (xs : List Text) :=
  match memberChoices .display x.name with
  | none => false
  | some choices => admitted .display x && allowed xs &&
      vs.all (fails choices xs) && fails choices xs (.object 4)

def start (x : Getter) (v : Value) (xs : List Text) :=
  ((initial xs).allocate (object x v)).2

def Reused (x : Getter) (xs : List Text) : List Value → Prop
  | [] => False
  | v::vs => Throws x (start x v xs) 5 v ∧ Replaced x (start x v xs) v vs

structure Observed (x : Getter) (inlineBag : Bool) (vs : List Value) (xs : List Text) : Prop where
  array : Arrays.literal (some 1) ((xs.map Record.string).map some) = some (own xs)
  joinedText : ArrayJoin.Stringifies dispatch (initial xs) (.object 4)
    (.normal (Record.string (joined xs)),initial xs)
  sequence : if inlineBag then Fresh x (initial xs) (vs ++ [Value.object 4])
    else Reused x xs (vs ++ [Value.object 4])

theorem chain {x : Getter} {vs xs} (ok : valid x vs xs = true) (inlineBag : Bool) :
    Observed x inlineBag vs xs := by
  unfold valid at ok
  split at ok
  next => cases ok
  next choices domain =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    have ready := ok.1.1.1
    have layout : Layout xs (initial xs) := ⟨rfl,rfl,rfl⟩
    refine ⟨allocated ok.1.1.2,stringifies layout ok.1.1.2,?_⟩
    have all : (vs ++ [Value.object 4]).all (fails choices xs) = true := by
      rw [List.all_append,Bool.and_eq_true,List.all_cons,Bool.and_eq_true]
      exact ⟨ok.1.2,ok.2,rfl⟩
    cases inlineBag with
    | true => exact fresh domain ready layout all
    | false =>
      have use (v : Value) (rest : List Value)
          (proof : (v::rest).all (fails choices xs) = true) : Reused x xs (v::rest) := by
        rw [List.all_cons,Bool.and_eq_true] at proof
        have loc := layout.alloc (object x v)
        have bag : (start x v xs).node 5 = some (object x v) := rfl
        have d := data ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).2) v
        exact ⟨failed domain ready loc bag d proof.1,replaced domain ready loc bag d proof.2⟩
      cases vs with
      | nil => exact use (.object 4) [] all
      | cons v tail => exact use v (tail ++ [Value.object 4]) all


end JsProof.Objects.Intl.Options.Vector
