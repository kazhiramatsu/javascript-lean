import Test262ArraySizeOrderEffects

/-!
The projected conversion call must be a full conversion according
to the shared ToPrimitive and ToNumber rules. Both lookups are repeated
on every invocation and use the actual post-callback heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySizeOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)
open Assign (indexKey)
open Iteration
open ArrayLocked.Read (literal fresh)

def found (m : Method) (h : Memory) : Bool :=
  decide (Indexed.read h source m.property = some (.object callback)) &&
    match m with
    | .exotic _ => true
    | .ordinary .. => decide (Indexed.read h source currentKey = some .undef)

def trigger (m : Method) (h : Memory) := do
  guard (found m h)
  body m h (inputs m)

structure Called (m : Method) (h : Memory) (n : Number) (t : Memory) : Prop where
  property : Get ArraySize.inert h source m.property (.object source) h.nodes.length
    (.normal (.object callback),h)
  run : body m h (inputs m) = some (n,t)
  number : SetLength.Converted (numbers m) (.object source) h (.normal n,t)

variable {m : Method} {h t : Memory} {n : Number}

theorem call_body (ok : body m h (inputs m) = some (n,t)) :
    (conversion m).call h (.object callback) (.object source) (inputs m) =
      some (.normal (.primitive (.number n)),t) := by
  change (do
    guard (decide (Value.object callback = Value.object callback ∧ Value.object source = Value.object source))
    let (result,z) ← body m h (inputs m)
    pure (Objects.Completion.normal (Value.primitive (.number result)),z)) = _
  rw [ok];rfl

theorem converted (ok : trigger m h = some (n,t)) : Called m h n t := by
  obtain ⟨_,guarded',ran⟩ := unpack ok
  obtain ⟨read,lookup⟩ := Bool.and_eq_true_iff.mp (guarded guarded')
  have selected := Indexed.get_data (of_decide_eq_true read) ArraySize.inert
  have invoked := call_body ran
  refine ⟨selected,ran,.value (x:=.primitive (.number n)) ?_ rfl⟩
  cases m with
  | exotic answer =>
    exact Conversion.Exotic.FromObject.called (out:=(.normal (.primitive (.number n)),t))
      (get_iff.mp selected) rfl rfl invoked
  | ordinary increment skip =>
    have noHook := Indexed.get_data (of_decide_eq_true lookup) ArraySize.inert
    exact Conversion.Exotic.FromObject.fallback (get_iff.mp noHook) rfl
      (.immediate (.called (out:=(.normal (.primitive (.number n)),t))
        (get_iff.mp selected) rfl invoked))

theorem Called.log {answer} (ok : Called (.exotic answer) h n t) :
    n = answer ∧ ∃ u j, Iteration.Append.Executes h
      (ArrayEnds.insert h.extra.log j j [.primitive (.text (ascii "number"))]).script u ∧
      Invoked (ArraySize.methods rangeProto) u.extra.receiver
        (.define .object (.object lockDesc)) u (.normal (.object u.extra.receiver),t) := by
  obtain ⟨u,added,rest⟩ := unpack ok.run
  obtain ⟨z,lockNow,done⟩ := unpack rest
  cases done
  obtain ⟨n,edit⟩ := (pushed added).2
  exact ⟨rfl,u,n,edit,locked lockNow⟩

theorem Called.counter {delta test} (ok : Called (.ordinary delta test) h n t) :
    ∃ next, Compound.ArithmeticNumber.sum h.extra.count delta = some next ∧
      ((next.strictEqual test = true ∧ t = bumped h next) ∨
       (next.strictEqual test = false ∧
        Invoked (ArraySize.methods rangeProto) h.extra.receiver
          (.define .object (.object lockDesc)) (bumped h next)
          (.normal (.object h.extra.receiver),t))) ∧
      ∀ call, Get call t t.extra.receiver lengthKey (.object t.extra.receiver) t.nodes.length
        (.normal (.primitive (.number n)),t) := by
  obtain ⟨next,sum,done,read⟩ := counted ok.run
  refine ⟨next,sum,?_,read⟩
  unfold afterCount at done
  split at done
  next equal => cases done;exact .inl ⟨equal,rfl⟩
  next diff => exact .inr ⟨Bool.eq_false_iff.mpr diff,locked done⟩
end JsProof.Test262.ArraySizeOrder
