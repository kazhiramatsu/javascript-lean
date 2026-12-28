import Test262VariableGlobalAmbient
import Test262VariableHoistLayout

/-!
Reduction to source-level strict comparisons. The two sides of a bitwise OR run in order. Since both deletes preserve the object, the guard stays false exactly when both results are false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableGlobal
open Objects
open Values (Text)
open GeneratorMeta (num ascii key strict)
open VariableHoist (allocate selfAssign success)

inductive Program where
  | alias (x : String) (initial property binding : Text)
  | deletion (x : String) (initial binding property : Text)
  | numeric (x : String) (initial expected : Nat)
  | loop (x : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Mode where
  | both | sloppy
  deriving Repr, DecidableEq, Lean.ToExpr

def family : Program → Mode
  | .deletion .. => .sloppy
  | _ => .both

def literal (s : Text) : Objects.Value := .primitive (.text s)

def Compare (g : Object) (r : Reference) (expected : Objects.Value) :=
  ∃ v, value g r = some v ∧ strict v expected = true

def comparisons (x : String) (v : Objects.Value) (p n : Text) :=
  Compare (store x v) (.field (ascii x)) (literal p) ∧
  Compare (store x v) (.name x) (literal n)

theorem compare_iff {x r v expected} (same : Reference.target r = key x) :
    Compare (store x v) r expected ↔ strict v expected = true := by
  have h : value (store x v) r = some v := by
    rw [value,same,descriptor_after]
  constructor
  · rintro ⟨u,k,ok⟩
    cases Option.some.inj (h.symm.trans k)
    exact ok
  · exact fun h' => ⟨_,h,h'⟩

def Denied (x : String) (g : Object) :=
  erase g (.name x) = some (.normal false,world g) ∧
  erase g (.field (ascii x)) = some (.normal false,world g)

def Observed : Program → Prop
  | .alias x v p n =>
    write (global x) (.field (ascii x)) (literal v) = some (store x (literal v)) ∧
    comparisons x (literal v) p n ∧
    VariableHoist.execute (.bare (key x)) (store x (literal v)) =
      some (.normal none,store x (literal v))
  | .deletion x v n p =>
    allocate false [key x,key x] = global x ∧ Denied x (global x) ∧
    write (global x) (.name x) (literal v) = some (store x (literal v)) ∧
    Denied x (store x (literal v)) ∧ comparisons x (literal v) p n
  | .numeric x v n =>
    selfAssign (key x) (global x) = success (global x) ∧
    write (global x) (.name x) (num v) = some (store x (num v)) ∧
    Compare (store x (num v)) (.name x) (num n)
  | .loop x =>
    enumerated x = true ∧
    ∃ t, Objects.ForIn.Walk (visit (ascii x)) (world (declared x)) (Objects.ForIn.start 0)
      (keys x) t ∧ (keys x).Nodup ∧ Marked t

def agrees (v p n : Text) : Bool :=
  strict (literal v) (literal p) && strict (literal v) (literal n)

theorem agrees_iff {x v p n} :
    agrees v p n = true ↔ comparisons x (literal v) p n := by
  rw [agrees,Bool.and_eq_true,comparisons,compare_iff (x := x) rfl,
    compare_iff (x := x) rfl]

def check : Program → Bool
  | .alias _ v p n | .deletion _ v n p => agrees v p n
  | .numeric _ v n => strict (num v) (num n)
  | .loop x => enumerated x

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | alias x v a b =>
    exact ⟨fun h => ⟨writes ..,(agrees_iff (x := x)).mp h,rfl⟩,fun h => (agrees_iff (x := x)).mpr h.2.1⟩
  | deletion x v a b =>
    exact ⟨fun h => ⟨duplicate _,nonconfigurable (descriptor _),writes ..,
        nonconfigurable (descriptor_after ..),(agrees_iff (x := x)).mp h⟩,
      fun h => (agrees_iff (x := x)).mpr h.2.2.2.2⟩
  | numeric x v n =>
    exact ⟨fun h => ⟨VariableHoist.self_bound (descriptor _),writes ..,
      (compare_iff (x := x) (r := .name x) (v := num v) rfl).mpr h⟩,fun h => (compare_iff (x := x) (r := .name x) (v := num v) rfl).mp h.2.2⟩
  | loop x => exact ⟨fun h => ⟨h,enumeration h⟩,fun h => h.1⟩

end JsProof.Test262.VariableGlobal
