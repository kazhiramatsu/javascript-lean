import ObjectArrayFromLaws
import ObjectArrayFromWrites
import ObjectArrayIndex

/-!
Array.from({length: n}, (_, i) => i) on an unchanged ordinary realm.
Source Get and length use ordinary properties. The fresh intrinsic result
has no observers in the mapper. Project its CreateDataProperty operations
to a reversed list of values while recording the actual ordered indices.
This permits a uniform proof for every legal array length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

abbrev V := Objects.Value
open Iteration.ArrayFrom (Ops Context Step Runs End index measured lengthOf)
open Assign (lengthKey indexKey)

namespace SourceArray

def descending : Nat → List Nat
  | 0 => []
  | k+1 => k :: descending k

def ascending (n : Nat) := (descending n).reverse

theorem length (n : Nat) : (descending n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descending,List.length_cons,ih]

theorem below {i n} (h : i ∈ descending n) : i < n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ t => exact Nat.lt_succ_of_lt (ih t)

def items (n : Nat) : Object :=
  Object.put {prototype:=some 1} lengthKey (.fresh (index n))

abbrev Log := List (Nat × V)
def emit (i : Nat) := (i,index i)
def state (n k : Nat) : Heap Log := ⟨[items n,{},{},{},{}],(descending k).map emit⟩

def ctx : Context := ⟨.object 2,.object 0,.object 3,.undef,0⟩

def hooks : Assignment.Closing.Hooks Log :=
  ⟨fun fn self args h =>
    match fn,self,args with
    | 3,.primitive .undef,[_,v] => (.normal v,h)
    | _,_,_ => (.typeError,h),
    fun _ f => decide (f = 3)⟩

def ops : Ops Log where
  hooks := hooks
  length := lengthOf hooks
  construct := fun h ctor size =>
    match ctor,size with
    | .object 2,some _ => some (.normal 4,h)
    | _,_ => none
  define := fun h target k v =>
    if target = 4 then some (.normal (),{h with extra:=(k,v)::h.extra}) else none
  finish := fun h target _ => if target = 4 then some (.normal (),h) else none

def complete (n : Nat) : End Log := ⟨.complete,.normal (.object 4),state n n⟩

theorem absent {n i} (small : i < Arrays.maxLength) :
    Get ops.hooks.call (state n i) 0 (indexKey i) (.object 0) 5
      (.normal .undef,state n i) := by
  have missing : (items n).own (indexKey i) = none := by
    rw [items,Object.own_put_other _ (Arrays.indexKey_not_length small)];rfl
  exact ⟨none,.parent (o:=items n) rfl missing rfl (.missing (o:={}) rfl rfl rfl),.absent⟩

theorem collect {n i k} (small : n ≤ Arrays.maxLength) (count : i+k = n) :
    Runs ctx ops (state n i) (.advance 4 (.arrayLike 0 n) i) (complete n) := by
  induction k generalizing i with
  | zero =>
    have eq : i = n := count
    subst i
    apply Runs.next (q:=.finish 4 n) (t:=state n n)
    · rw [Step,Iteration.ArrayFrom.action,ite_eq_right (Nat.lt_irrefl n)]
      exact ⟨rfl,rfl⟩
    · exact .next (q:=.stop .complete (.normal (.object 4)))
        (t:=state n n) ⟨.normal (),rfl,rfl⟩ .stop
  | succ k ih =>
    have next : i+1+k = n := by rw [Nat.add_right_comm,Nat.add_assoc,count]
    have lt : i < n := by rw [← count];exact Nat.succ_le_succ (Nat.le_add_right i k)
    apply Runs.next (q:=.map 4 (.arrayLike 0 n) i .undef) (t:=state n i)
    · rw [Step,Iteration.ArrayFrom.action,ite_eq_left lt]
      exact ⟨.normal .undef,absent (n:=n) (Nat.lt_of_lt_of_le lt small),rfl⟩
    · exact .next (q:=.define 4 (.arrayLike 0 n) i (index i)) (t:=state n i)
        ⟨.normal (index i),rfl,rfl⟩ (.next ⟨.normal (),rfl,rfl⟩ (ih next))

theorem created {n} (small : n ≤ Arrays.maxLength) :
    Runs ctx ops (state n 0) .start (complete n) := by
  have bound := Nat.le_trans small (show Arrays.maxLength ≤ ArraySearch.limit by decide)
  have size : ops.length (state n 0) 0 = some (.normal n,state n 0) := by
    apply measured _ bound
    exact ⟨some ⟨0,.fresh (index n)⟩,.own (o:=items n) rfl (Object.own_put ..),.data⟩
  refine .next (q:=.lookup) (t:=state n 0) ⟨rfl,rfl⟩ ?_
  refine .next (q:=.checked 0 .undef) (t:=state n 0)
    ⟨.normal .undef,⟨none,.parent (o:=items n) rfl rfl rfl
      (.missing (o:={}) rfl rfl rfl),.absent⟩,rfl⟩ ?_
  refine .next (q:=.length 0) (t:=state n 0) ⟨rfl,rfl⟩ ?_
  refine .next (q:=.construct 0 (.inl n)) (t:=state n 0) ⟨.normal n,size,rfl⟩ ?_
  exact .next (Iteration.ArrayFrom.array_like_args bound rfl) (collect small (Nat.zero_add _))

end SourceArray
end JsProof.Test262.TypedSortStable
