import Test262ArrayLocaleElementsLayout

/-!
Invoke the same own method on each object occurrence. A restricted
shared var environment projects to the Number counter. It can only
be updated by this callback. Each allowed update is exact in binary64.
Null and undefined produce empty text and never enter the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArrayJoin (Picks item)
open GeneratorMeta (ascii)
open ObjectLocale (localeKey)
set_option exponentiation.threshold 4096

def observer : Invocation.Operations Nat where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  get h i k v := Objects.get (fun _ _ _ u => (.typeError,u)) h i k v 4
  callable _ i := i == 1
  call h i self _ :=
    if i = 1 ∧ self = .object 0 then some (.normal .undef,{h with extra:=h.extra+1})
    else none

def ops : TypedArrays.Locale.Ops Nat where
  base := ArraySearch.ordinary (fun _ _ _ h => (.typeError,h)) (fun _ _ => none)
    fun h v => do
      let .primitive (.number n) := v | none
      return (.normal (ArraySearch.truncate n),h)
  invoke h v args := Invocation.invoke observer h v localeKey args
  text h v := match v with
    | .primitive .undef => some (.normal (ascii "undefined"),h)
    | _ => none

def Cell.text : Cell → Text
  | .object => ascii "undefined"
  | _ => []

def next (n : Nat) : Cell → Nat
  | .object => n+1
  | _ => n

def count (n : Nat) : List Cell → Nat
  | [] => n
  | x::xs => count (next n x) xs

theorem bounded (n : Nat) (xs : List Cell) : count n xs ≤ n + xs.length := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    apply Nat.le_trans (ih _)
    rw [List.length_cons,Nat.add_comm xs.length 1,← Nat.add_assoc]
    cases x <;> exact Nat.add_le_add_right (by first | exact Nat.le_refl _ | exact Nat.le_succ _) _

variable {l : Layout} {x : Cell} {n k : Nat} {xs : List Cell}

theorem called (l : Layout) (n : Nat) (args : List V) :
    Invocation.Invoked observer (l.heap n) (.object 0) localeKey args
      (.normal .undef,l.heap (n+1)) :=
  Invocation.invoke_iff.mp rfl

theorem element (x : Cell) (l : Layout) (n : Nat) (args : List V) :
    ArrayJoin.element (ops.adapt args) (l.heap n) x.value =
      some (.normal x.text,l.heap (next n x)) := by
  cases x <;> rfl

theorem measured (l : Layout) (small : l.items.length ≤ Arrays.maxLength) (args : List V) :
    ArrayJoin.measure (ops.adapt args) (l.heap 0) 3 =
      some (.normal (l.items.map Cell.text).length,l.heap 0) := by
  have got : ops.base.get (l.heap 0) 3 Assign.lengthKey =
      some (.normal (.primitive (.number (.ofNat l.items.length))),l.heap 0) :=
    get_iff.mp ⟨_,.own (o:=l.array) rfl (size l),.data⟩
  rw [ArrayJoin.length_read (ops:=ops.adapt args) got,List.length_map]
  change some (Objects.Completion.normal
    (ArraySearch.toLength (ArraySearch.truncate (.ofNat l.items.length))),l.heap 0) = _
  rw [ArraySearch.length_nat (Nat.le_trans small (by decide))]

theorem picks (small : l.items.length ≤ Arrays.maxLength)
    (align : ∀ i, item l.items (k+i) = item xs i) (args : List V) (n : Nat) :
    Picks (ops.adapt args) 3 (l.heap n) k (xs.map Cell.text) (l.heap (count n xs)) := by
  induction xs generalizing k n with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨_,hit⟩ := selected (x:=x) n small (align 0)
    refine .more (v:=x.value) (t:=l.heap n) (u:=l.heap (next n x))
      (get_iff.mp ⟨_,hit,.data⟩) (element x l n args) (ih ?_ _)
    intro j
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact align (j+1)
end JsProof.Test262.ArrayLocaleElements
