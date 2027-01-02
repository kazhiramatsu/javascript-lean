import JModelArrayBareMethods

/-!
The rejection observation ranges over actual method implementations
and arbitrary heaps and budgets. Search has no probes. Callback methods
have no visits. Sorting keeps the original comparator prerequisite.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BareArray
open Objects Flow
open Objects.ArrayBare (Method Stops flatten)
open Test262.GeneratorMeta (V)
open Flow.Effect (Implements)
variable {S : Type} {h : Heap S} {v : V} {xs : List V} {fuel : Nat} {method : Method}

def Rejected (h : Heap S) (self : V) (xs : List V) (fuel : Nat) : Method → Prop
  | .callback m => ∀ ops, CallbackSegment.Bounded ops h
      ⟨m,self,xs.head?.getD .undef,xs.tail.head?⟩ fuel ⟨.typeError,h,[]⟩
  | .update m => ∀ ops, Refuses h
      (EditSchedule.invoke (ArrayMethods.edit ops) ⟨m,self,xs⟩ fuel)
  | .range m => ∀ ops, Refuses h
      (RangeSchedule.invoke (ArrayMethods.range ops) ⟨m,self,xs⟩ fuel)
  | .search m => ∀ ops, Searching ops h
      ⟨m,self,xs.head?.getD .undef,xs.tail.head?⟩ fuel
  | .sort m => ∀ (ops : ArraySort.Ops S) key,
      ops.comparison h (xs.head?.getD .undef) = some (some key) →
      Refuses h (SortSchedule.invoke (ArrayMethods.range ops.range) ops
        ⟨m,self,xs.head?.getD .undef⟩ fuel)
  | .iterator k => ∀ ops, Refuses h (iterator (ArrayMethods.search ops) k self)
  | .flat mapping => ∀ ops width,
      Refuses h (flat ops width fuel (flatten mapping (xs.head?.getD .undef) xs.tail.head?) self)
  | .concat => ∀ ops, Refuses h (ConcatSchedule.invoke (concat ops) .reserve self xs fuel)
  | .locale => ∀ ops sep, ArrayTextVM.Route ops h self sep xs fuel .typeError h
  | .join => ∀ ops, Refuses h (JoinSchedule.invoke (ArrayTextVM.join ops)
      self (xs.head?.getD .undef) fuel)
  | .stringify => ∀ ops, Refuses h (JoinDispatch.stringify (ArrayTextVM.stringify ops) ops self)

theorem rejected_iff : Rejected h v xs fuel method ↔ Stops h v xs fuel method := by
  cases method with
  | callback => exact forall_congr' fun _ => CallbackSegment.run_iff
  | update => exact forall_congr' fun o =>
      Implements.trace (EditSchedule.invoke_iff (ArrayMethods.edit_ok o) _ _)
  | range => exact forall_congr' fun o =>
      Implements.trace (RangeSchedule.invoke_iff (ArrayMethods.range_ok o) _ _)
  | search => exact forall_congr' fun _ => searching_iff
  | sort => exact forall_congr' fun o => forall_congr' fun _ => forall_congr' fun _ =>
      Implements.trace (SortSchedule.invoke_iff (ops:=o) (ArrayMethods.range_ok o.range) _ _)
  | iterator => exact forall_congr' fun o => iterator_iff (ArrayMethods.search_ok o)
  | flat => exact forall_congr' fun _ => forall_congr' fun _ => flat_iff
  | concat => exact forall_congr' fun o =>
      Implements.trace (ConcatSchedule.invoke_iff (concat_ok o) _ _ _)
  | locale => exact forall_congr' fun _ => forall_congr' fun _ => ArrayTextVM.executed
  | join => exact forall_congr' fun o =>
      Implements.trace (JoinSchedule.invoke_iff (ArrayTextVM.join_ok o) _ _ _)
  | stringify => exact forall_congr' fun o =>
      Implements.trace (JoinDispatch.stringify_iff (ArrayTextVM.stringify_ok o) _)

theorem rejected (h : Heap S) (xs : List V) (fuel : Nat) (m : Method) :
    Rejected h .undef xs fuel m :=
  rejected_iff.mpr (Objects.ArrayBare.stops h xs fuel m)

end JsProof.JSCert.Registered.BareArray
