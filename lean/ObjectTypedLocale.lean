import ObjectTypedJoin

/-!
ECMA-262 (2025) §23.2.3.31 and §23.1.3.32. Capture the internal
length, skip nullish elements and apply Invoke followed by ToString at
each remaining index. A caller supplies the locale's separator. The
ordinary edition supplies no arguments. An Intl host can pass its two
optional arguments. The iterator body reuses the left-to-right ArrayJoin
trace without calling the plain join delimiter conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Locale
open Values

open ArrayJoin (Visits scan Plan)
open Outcome (after Follows after_iff)
variable {S : Type}

structure Ops (S : Type) where
  base : ArraySearch.Ops S
  invoke : Heap S → Value → List Value → Option (Outcome S Value)
  text : Heap S → Value → Option (Outcome S Text)

def Ops.adapt (ops : Ops S) (args : List Value) : ArrayJoin.Ops S :=
  ⟨ops.base,fun h v => after (ops.invoke h v args) fun x t => ops.text t x⟩

def run (ops : Ops S) (w : Witness) (h : Heap S) (sep : Text) (args : List Value) : Option (Outcome S Text) :=
  match w.length with
  | none => some (.typeError,h)
  | some n => scan (ops.adapt args) ⟨w.id,n,sep⟩ h 0 [] n

inductive Ran (ops : Ops S) (w : Witness) (h : Heap S) (sep : Text) (args : List Value) :
    Outcome S Text → Nat → Prop where
  | invalid : w.length = none → Ran ops w h sep args (.typeError,h) 0
  | valid : w.length = some n → Visits (ops.adapt args) ⟨w.id,n,sep⟩ h 0 [] out work →
      Ran ops w h sep args out work

variable {ops : Ops S} {h t : Heap S} {v e : Value} {args : List Value} {w : Witness}
  {n work i k : Nat} {out other : Outcome S Text} {sep a b : Text} {p : Plan}

theorem ran_iff : run ops w h sep args = some out ↔ ∃ count, Ran ops w h sep args out count := by
  constructor
  · intro ok
    cases size : w.length with
    | none => rw [run,size] at ok;cases ok;exact ⟨_,.invalid size⟩
    | some n =>
      rw [run,size] at ok
      obtain ⟨_,done,_⟩ := ArrayJoin.scan_iff.mp ok
      exact ⟨_,.valid size done⟩
  · rintro ⟨_,ran⟩
    cases ran with
    | invalid size => rw [run,size]
    | valid size done => rw [run,size];exact done.complete

theorem Ran.unique (first : Ran ops w h sep args out work)
    (second : Ran ops w h sep args other n) : out = other :=
  Option.some.inj ((ran_iff.mpr ⟨_,first⟩).symm.trans (ran_iff.mpr ⟨_,second⟩))

theorem Ran.bound (run : Ran ops w h sep args out work) :
    work ≤ w.length.getD 0 := by
  cases run with
  | invalid => exact Nat.zero_le _
  | valid size done => rw [size];exact done.bound

theorem Ran.complete (run : Ran ops w h sep args (.normal b,t) work) :
    w.length = some work := by
  cases run with
  | valid size done => rw [ArrayJoin.normal_count done];exact size

theorem empty (size : w.length = some 0) :
    Ran ops w h sep args (.normal [],h) 0 := .valid size (.done (Nat.not_lt_zero _))

theorem invoked (live : v ≠ .undef ∧ v ≠ .primitive .null) :
    ArrayJoin.element (ops.adapt args) h v = some out ↔
      Follows (fun r => ops.invoke h v args = some r)
        (fun x t r => ops.text t x = some r) out := by
  have eq : ArrayJoin.element (ops.adapt args) h v =
      after (ops.invoke h v args) (fun x t => ops.text t x) := by
    cases v with
    | primitive d =>
      cases d with
      | undef => exact False.elim (live.1 rfl)
      | null => exact False.elim (live.2 rfl)
      | _ => rfl
    | _ => rfl
  rw [eq]
  exact after_iff (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)

theorem get (read : ops.base.get h i (Assign.indexKey k) = some (.normal v,t)) :
    ArrayJoin.read (ops.adapt args) h i k = ArrayJoin.element (ops.adapt args) t v :=
  ArrayJoin.element_read (ops:=ops.adapt args) read

theorem stopped (head : ArrayJoin.lead p k a = some b)
    (bad : ArrayJoin.read (ops.adapt args) h p.source k = some (.throwValue e,t)) :
    ArrayJoin.advance (ops.adapt args) p h k a = some (.throwValue e,t) := by
  rw [ArrayJoin.advance,head,bad]
  rfl

theorem interrupted (yes : k < p.length) (head : ArrayJoin.lead p k a = some b)
    (bad : ArrayJoin.read (ops.adapt args) h p.source k = some (.throwValue e,t)) :
    Visits (ops.adapt args) p h k a (.throwValue e,t) 1 :=
  .thrown yes (stopped head bad)

end JsProof.Objects.TypedArrays.Locale
