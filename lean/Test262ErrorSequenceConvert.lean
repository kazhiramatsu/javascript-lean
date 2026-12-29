import Test262ErrorSequenceAccess

/-!
The first AggregateError client observes direct and indirect Symbols. The second aborts successively at @@toPrimitive with the string hint, toString and valueOf. Every abort works for all iterator continuations and keeps the original Test262Error identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorSequence
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open Objects.ErrorText (messageKey)
open ErrorCause (causeKey hidden)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)

def blank := Labels.mk [] [] [] []

def initialAgg (h : Store) := allocate (before h) 20
def returnedSymbol := initialAgg (realm blank)
def secondSymbol := initialAgg returnedSymbol
def rejectedSymbol := event secondSymbol .symbol

def SymbolFailure (iterator : Finish (List Event)) :=
  agg blank (realm blank) (.symbol 2) iterator = some (.typeError,returnedSymbol) ∧
  returnedSymbol.extra = [] ∧
  agg blank returnedSymbol (.object 32) iterator = some (.typeError,rejectedSymbol) ∧
  rejectedSymbol.extra = [.symbol] ∧
  rejectedSymbol.node (before returnedSymbol).nodes.length = some (ErrorRender.make 20 none)

theorem symbol_failure (iterator : Finish (List Event)) : SymbolFailure iterator :=
  ⟨no_options_or_iterator_typeError (v:=.symbol 2) (op:=ops blank) (h:=returnedSymbol)
    (by intro e;cases e) rfl (access blank) .undef iterator (before (realm blank)).nodes.length,
    rfl,no_options_or_iterator_typeError (v:=.object 32) (op:=ops blank) (h:=secondSymbol)
    (by intro e;cases e) rfl (access blank) .undef iterator (before returnedSymbol).nodes.length,
    rfl,rfl⟩

def dropped (h : Store) (e : Event) := (fail (initialAgg h) e []).2
def firstDrop (s : Labels) := dropped (realm s) .exotic
def secondDrop (s : Labels) := dropped (firstDrop s) .showText
def thirdDrop (s : Labels) := dropped (secondDrop s) .valueOf

def ThrowsAt (s : Labels) (h : Store) (i : ObjectId) (e : Event) :=
  let t := initialAgg h
  let u := dropped h e
  Strings.toText (ops s) t (.object i) = some (.throwValue (.object t.nodes.length),u) ∧
  (∀ iterator, agg s h (.object i) iterator = some (.throwValue (.object t.nodes.length),u)) ∧
  Exception u t.nodes.length [] ∧
  u.node (before h).nodes.length = some (ErrorRender.make 20 none)

theorem throw_at {s : Labels} {h : Store} {i : ObjectId} {e : Event}
    (cast : Strings.toText (ops s) (initialAgg h) (.object i) =
      some (.throwValue (.object (initialAgg h).nodes.length),dropped h e))
    (prot : Get (onRead s) (before h) 19 (varKey "prototype") (.object 19) 1
      (.normal (.object 20),before h))
    (brand : Exception (dropped h e) (initialAgg h).nodes.length []) :
    ThrowsAt s h i e := by
  refine ⟨cast,?_,brand,?_⟩
  · intro iterator
    rw [agg,allocated prot]
    exact no_options_or_iterator (by intro bad;cases bad) cast _ _ _ _
  · exact (thrown (initialAgg h) e []).2.2.2.2 _ _ ((before h).node_allocate (ErrorRender.make 20 none))

def HookFailures (s : Labels) :=
  ThrowsAt s (realm s) 36 .exotic ∧
  ThrowsAt s (firstDrop s) 37 .showText ∧
  ThrowsAt s (secondDrop s) 38 .valueOf ∧
  (firstDrop s).extra = [.exotic] ∧
  (secondDrop s).extra = [.exotic,.showText] ∧
  (thirdDrop s).extra = [.exotic,.showText,.valueOf]

theorem hook_failures (s : Labels) : HookFailures s :=
  ⟨throw_at rfl (get_iff.mpr rfl) ⟨rfl,get_iff.mpr rfl⟩,
    throw_at rfl (get_iff.mpr rfl) ⟨rfl,get_iff.mpr rfl⟩,
    throw_at rfl (get_iff.mpr rfl) ⟨rfl,get_iff.mpr rfl⟩,
    rfl,rfl,rfl⟩

end JsProof.Test262.ErrorSequence
