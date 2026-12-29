import ObjectArraySort
import ObjectArrayFlatInvoke
import ObjectArrayConcat
import ObjectArrayJoinDispatch
import ObjectArrayLocale
import ObjectIteratorIndexed

/-!
ECMA-262 (2025) §§13.3.6.2 and 23.1.3. Array intrinsics used as bare
functions receive undefined even in a non-strict Script. Their first
object conversion fails without reading user properties, running
callbacks, allocating species, or touching argument conversion hooks.
For sort the prior comparator check must succeed. All later operation
hooks and execution budgets are universally quantified.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayBare

inductive Method where
  | callback (m : ArrayCallback.Method)
  | update (m : ArrayUpdate.Method)
  | range (m : ArrayRange.Method)
  | search (m : ArraySearch.Method)
  | sort (m : ArraySort.Method)
  | iterator (k : Iteration.Indexed.Kind)
  | flat (mapping : Bool)
  | concat | locale | join | stringify
  deriving Lean.ToExpr, Repr

variable {S : Type}

-- ToObject precedes CreateArrayIterator for keys, values and entries.
def create (ops : ArraySearch.Ops S) (kind : Iteration.Indexed.Kind)
    (h : Heap S) (v : Value) : Option (Outcome S (Iteration.Indexed.World S)) :=
  (ArraySearch.toObject ops h v).map fun out =>
    Outcome.map (fun i => Iteration.Indexed.start out.2 i kind) out

def flatten (mapping : Bool) (first : Value) (extra : Option Value) : ArrayFlat.Method :=
  if mapping then .flatMap first (extra.getD .undef) else .flat first

def Stops (h : Heap S) (self : Value) (args : List Value) (budget : Nat) : Method → Prop
  | .callback m => ∀ ops, ArrayCallback.run ops h
      ⟨m,self,args.head?.getD .undef,args.tail.head?⟩ budget = some ⟨.typeError,h,[]⟩
  | .update m => ∀ ops, ArrayUpdate.invoke ops h ⟨m,self,args⟩ budget = some (.typeError,h)
  | .range m => ∀ ops, ArrayRange.invoke ops h ⟨m,self,args⟩ budget = some (.typeError,h)
  | .search m => ∀ ops, ArraySearch.run ops h
      ⟨m,self,args.head?.getD .undef,args.tail.head?⟩ budget = some ⟨.typeError,h,[]⟩
  | .sort m => ∀ (ops : ArraySort.Ops S) key,
      ops.comparison h (args.head?.getD .undef) = some (some key) →
      ArraySort.invoke ops h ⟨m,self,args.head?.getD .undef⟩ budget = some (.typeError,h)
  | .iterator k => ∀ ops, create ops k h self = some (.typeError,h)
  | .flat mapping => ∀ ops width, ArrayFlat.invoke ops width budget h
      ⟨flatten mapping (args.head?.getD .undef) args.tail.head?,self⟩ = some (.typeError,h)
  | .concat => ∀ ops, ArrayConcat.invoke ops h self args budget = some (.typeError,h)
  | .locale => ∀ ops sep, ArrayLocale.run ops h self sep args budget = some (.typeError,h)
  | .join => ∀ ops, ArrayJoin.invoke ops h self (args.head?.getD .undef) budget = some (.typeError,h)
  | .stringify => ∀ ops, ArrayJoin.stringify ops h self = some (.typeError,h)

theorem stops (h : Heap S) (args : List Value) (budget : Nat) (m : Method) :
    Stops h .undef args budget m := by
  cases m with
  | update m =>
    cases m <;> exact fun _ => rfl
  | sort m =>
    intro ops key cmp
    rw [ArraySort.invoke,ArraySort.prepare]
    dsimp only
    rw [cmp]
    rfl
  | flat | locale => exact fun _ _ => rfl
  | _ => exact fun _ => rfl

end JsProof.Objects.ArrayBare
