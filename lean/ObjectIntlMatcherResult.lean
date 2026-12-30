import ObjectIntlMatcher

/-!
A valid localeMatcher returns a fresh ordinary array independently of
the implementation's locale inventory. An invalid spelling allocates
a fresh RangeError in this realm before any matching is attempted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Matcher
open Values (Text)
open Filter (Match filter)
open ResolvedRequest (Resolution)
open Options (validate)

def subset (d : Resolution) (m : Match) (t : Text) := filter m t [d.name]

structure Returned (d : Resolution) (m : Match) (ops : Strings.Ops Unit) (v : Value)
    (t : Text) : Prop where
  init : Initial d ops v
  selected : choose ops (realm d v) = some (.normal (.accepted t),realm d v)
  support : subset d m t = [] ∨ subset d m t = [d.name]
  result : run d m ops v = some (Canonical.normal 4 (realm d v) (subset d m t))
  built : Canonical.Created 4 (realm d v) (subset d m t)

structure Rejected (d : Resolution) (ops : Strings.Ops Unit) (v : Value) (t : Text) : Prop where
  init : Initial d ops v
  rendered : Strings.Coerced ops (realm d v) v .string ops.codec.asText (.normal t,realm d v)
  differs : ∀ name ∈ names, Options.ascii name ≠ t
  selected : choose ops (realm d v) = some (.normal .rangeError,realm d v)
  result : ∀ m, run d m ops v = some (LocaleEntry.range 5 (realm d v))
  own : (LocaleEntry.range 5 (realm d v)).2.node (realm d v).nodes.length =
    some {prototype:=some 5}

variable {d : Resolution} {ops : Strings.Ops Unit} {v : Value} {t : Text}

theorem returned (m : Match) (ok : choose ops (realm d v) = some (.normal (.accepted t),realm d v)) :
    Returned d m ops v t := by
  have bound : (subset d m t).length ≤ Arrays.maxLength :=
    Nat.le_trans (Filter.bounded m t [d.name]) (by change 1 ≤ Arrays.maxLength; decide)
  have created := Canonical.created 4 (realm d v) bound
  refine ⟨initial ..,ok,?_,?_,created⟩
  · rw [subset,filter,List.filter_cons]
    split
    · exact .inr rfl
    · exact .inl rfl
  · rw [run,ok]
    exact created.returned

theorem rejected (nonempty : v ≠ .undef)
    (text : Strings.Coerced ops (realm d v) v .string ops.codec.asText (.normal t,realm d v))
    (bad : validate names t = .rangeError) : Rejected d ops v t := by
  have ok := present nonempty text
  rw [bad] at ok
  refine ⟨initial ..,text,Options.rejected bad,ok,?_,Heap.node_allocate ..⟩
  intro m
  rw [run,ok]
  rfl

end JsProof.Objects.Intl.Matcher
