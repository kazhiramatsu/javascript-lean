import ObjectIntlLocaleSlotList

/-!
Dense traversal performs LengthOfArrayLike, HasProperty, Get, then the
slot-aware conversion. The array path accepts only modeled ordinary arrays.
The direct object path creates a temporary singleton using that same slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleSlot
open Values (Text)
open Canonical (Tags add)
open ArrayCallback.Dense (base buffer Suffix data)
open Outcome (after)
open ArraySearch (toLength truncate)

variable {S : Type}

def walk (call : Calls S) (ops : Strings.Ops S) (r : Registry) (i : ObjectId) :
    Nat → Nat → Tags → Heap S → Option (Outcome S Tags)
  | 0,_,seen,h => some (.normal seen,h)
  | n+1,k,seen,h =>
    after ((base call).has h i (Assign.indexKey k)) fun found b => do
      guard found
      after ((base call).get b i (Assign.indexKey k)) fun v c =>
        after (Canonical.render (usingSlots call ops r) c v) fun s t => do
          let x ← read s
          walk call ops r i n (k+1) (add seen x.tag) t

def scan (call : Calls S) (ops : Strings.Ops S) (r : Registry) (i : ObjectId)
    (h : Heap S) : Option (Outcome S Tags) :=
  after ((base call).get h i Assign.lengthKey) fun value b =>
    after (Strings.toNumber ops b value) fun n c =>
      walk call ops r i (toLength (truncate n)) 0 [] c

theorem traverse {r : Registry} {h : Heap S} {i k : Nat} {xs vs : List Value}
    {p : Option ObjectId} {seen result : Tags} (call : Calls S) (ops : Strings.Ops S)
    (node : h.node i = some (buffer p xs)) (size : xs.length ≤ Arrays.maxLength)
    (remaining : Suffix xs k vs) (ok : collect r seen vs = some result) :
    walk call ops r i vs.length k seen h = some (.normal result,h) := by
  induction vs generalizing seen k with
  | nil => cases ok; rfl
  | cons v vs ih =>
    obtain ⟨s,got,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨x,hit,step⟩ := Assign.bind_some_iff.mp more
    obtain ⟨before,atK,next⟩ := remaining.next
    have access := Locales.present call node size before atK
    rw [List.length_cons,walk,access.has]
    change after ((base call).get h i _) _ = _
    rw [access.get]
    change after (Canonical.render (usingSlots call ops r) h v) _ = _
    rw [rendered got (read_ok hit) h call ops]
    change (read s).bind _ = _
    rw [hit]
    exact ih next step

theorem traversed {r : Registry} {h : Heap S} {i : Nat} {xs : List Value}
    {p : Option ObjectId} {result : Tags} (call : Calls S) (ops : Strings.Ops S)
    (node : h.node i = some (buffer p xs)) (size : xs.length ≤ Arrays.maxLength)
    (ok : collect r [] xs = some result) :
    scan call ops r i h = some (.normal result,h) := by
  have measured := (data call node (key:=Assign.lengthKey) (x:=ArrayCallback.indexValue xs.length)
    (w:=true) (e:=false) (c:=false) rfl).2
  have len : toLength (truncate (.ofNat xs.length)) = xs.length :=
    ArraySearch.length_nat (Nat.le_trans size (by decide))
  rw [scan,measured]
  change walk call ops r i (toLength (truncate (.ofNat xs.length))) 0 [] h = _
  rw [len]
  exact traverse call ops node size (ArrayCallback.Dense.start _) ok

end JsProof.Objects.Intl.LocaleSlot
