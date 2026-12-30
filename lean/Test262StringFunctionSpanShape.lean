import Test262StringFunctionSpanCoerce

/-! The common syntactic facts needed from §20.2.1.1.1 and
§20.2.3.5. Both the generated ordinary function source and every
permitted NativeFunction spelling contain the function terminal
and the opening parenthesis of the parameter list. The parameter
contents and all whitespace are irrelevant. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringFunctionSpan
open Objects
open Objects.Strings (Segment)
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringReplaceConstruct (functionBinding functionPrototypeBinding)

def keyword := Assignments.ascii "function"

def Spelling (t : Text) :=
  ∃ first rest, t = first ++ keyword ++ rest ∧ CallableNumeric.Marked rest

def Display.Valid (s : Display) :=
  Text.Representable s.declaredText ∧ Text.Representable s.generatedText ∧
    Spelling s.generatedText

theorem generated_source : Spelling (Assignments.ascii "function anonymous(\n) {\n\n}") := by
  exact ⟨[],Assignments.ascii " anonymous(\n) {\n\n}",rfl,
    List.mem_append_right (Assignments.ascii " anonymous") (.head (Assignments.ascii "\n) {\n\n}"))⟩

theorem admissible (declaredText : Text) (ok : Text.Representable declaredText) :
    Display.Valid ⟨declaredText,Assignments.ascii "function anonymous(\n) {\n\n}"⟩ :=
  ⟨ok,Strings.allowed_iff.mp rfl,generated_source⟩

theorem long (ok : Spelling t) : 8 ≤ t.length := by
  obtain ⟨first,rest,rfl,_⟩ := ok
  rw [List.length_append,List.length_append]
  exact Nat.le_trans (Nat.le_add_left 8 first.length) (Nat.le_add_right _ _)

theorem marked (ok : Spelling t) : CallableNumeric.Marked t := by
  obtain ⟨first,rest,rfl,last⟩ := ok
  exact List.mem_append_right _ last

def take (s : Text) (n : Nat) := Segment.slice.answer s (.natural 0) (some (.natural n))

theorem size (s : Text) (small : n ≤ s.length) : (take s n).length = n := by
  rw [take,Segment.answer,Strings.Span.length (Segment.valid ..)]
  change min s.length n - min s.length 0 = n
  rw [Nat.min_eq_right small,Nat.min_eq_right (Nat.zero_le _),Nat.sub_zero]

theorem empty (s : Text) :
    Segment.substring.answer s (.natural 0) (some (.natural 0)) = [] := by
  apply Strings.Span.empty
  change max (min s.length 0) (min s.length 0) ≤ min (min s.length 0) (min s.length 0)
  rw [Nat.max_self,Nat.min_self]
  exact Nat.le_refl _

end JsProof.Test262.StringFunctionSpan
