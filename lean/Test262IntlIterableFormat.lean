import Test262IntlIterableChecks

/-!
Successful nonempty calls discard the locale-dependent return value.
For each template selection the result still has to be constructible.
All iterator callback effects and checks are preserved by both paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values Objects


open Intl.StringList (Items)
open Intl.ListParts (Select parts format Preserved)
open Objects (Completion)

def finish (m : Method) (sel : Select) (xs : Items) (h : Memory) : Option Reply :=
  match m with
  | .format => some (.normal (.primitive (.text (format sel xs))),h)
  | .parts => Intl.ListParts.create 0 arrayProto h (parts sel true xs)

def evaluation (m : Method) (sel : Select) (exit : Objects.Completion Items) (h : Memory) :=
  Outcome.after (some (exit,h)) (finish m sel)

inductive Completed (m : Method) (sel : Select) (h : Memory) : Expected → Reply → Prop where
  | ok (result : finish m sel xs h = some (.normal v,t))
      (frame : Preserved h t) : Completed m sel h .success (.normal v,t)
  | type : Completed m sel h .type (.typeError,h)
  | custom (actual : Get silent h i (key "constructor") (.object i) 2
      (.normal (.object errorCtor),t)) : Completed m sel h .custom (.throwValue (.object i),h)

theorem completed {expected exit h} (p : Verdict h expected exit) (m : Method) (s : Select) :
    ∃ result, evaluation m s exit h = some result ∧ Completed m s h expected result ∧
      Preserved h result.2 := by
  have same : Preserved h h := ⟨rfl,fun _ _ e => e⟩
  cases p with
  | type => exact ⟨_,rfl,.type,same⟩
  | custom obs => exact ⟨_,rfl,.custom obs,same⟩
  | ok small =>
    cases m with
    | format => exact ⟨_,rfl,.ok (xs:=_) rfl same,same⟩
    | parts =>
      obtain ⟨t,done,kept,_⟩ := Intl.ListParts.completion 0 arrayProto (h:=h)
        (Intl.ListParts.capacity s small)
      exact ⟨_,done,.ok done kept,kept⟩

def missing (m : Method) (s : Select) (h : Memory) (ops : Assignment.Closing.Hooks Log) :=
  Outcome.after (Intl.StringList.run ops symbol 0 .undef h) (finish m s)

theorem empty_text (s : Select) (h ops) :
    missing .format s h ops = some (.normal (.primitive (.text [])),h) := rfl

theorem empty_parts (s : Select) (h ops) :
    ∃ t, missing .parts s h ops = some (.normal (.object h.nodes.length),t) ∧
      h.node h.nodes.length = none ∧ t.node h.nodes.length =
        some (Arrays.build (some arrayProto) 0 []) ∧
      ∀ call, Get call t h.nodes.length Assign.lengthKey (.object h.nodes.length) 1
        (.normal (number 0),t) := by
  obtain ⟨t,done,_,fresh,node⟩ := Intl.ListParts.completion 0 arrayProto (h:=h)
    (Intl.ListParts.capacity (xs:=[]) s (Nat.zero_le _))
  refine ⟨t,done,fresh,node,fun call => ?_⟩
  exact ⟨some ⟨h.nodes.length,Arrays.lengthDesc 0 true⟩,.own node rfl,.data⟩

end JsProof.Test262.IntlIterable
