import ObjectIntlArrayValue

/-!
Range failures at a finite GetOption site. A primitive or a real
Array object is converted before exact string membership is checked.
A non-member is never accepted merely because each entry in the
original Array would have been an allowed option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Vector
open Values (Text)

def site : Site := ⟨.display,false⟩
def fails (choices : List String) (xs : List Text) (v : Value) :=
  if v = .object 4 then allowed xs && Strings.allowed (joined xs) &&
    decide (validate choices (joined xs) = Decision.rangeError)
  else Range.invalid choices v

structure Throws (x : Getter) (h : Store) (i : ObjectId) (v : Value) : Prop where
  options : ∀ box, site.prepare box h (.object i) = some ⟨.normal i,h,[]⟩
  source : ReadTo .display Coercion.reject h i x.name v (keys .display)
  mismatch : ∃ choices text, memberChoices .display x.name = some choices ∧
    (∀ id, Strings.Coerced (ops id) h v .string Range.codec.asText (.normal text,h)) ∧
    ∀ c ∈ choices, ascii c ≠ text
  error : ∀ id, getString .display x.name (ops id) Coercion.reject i h =
    some (.normal .rangeError,h)

variable {x : Getter} {h : Store} {xs : List Text} {v : Value} {o : Object}
  {i : ObjectId} {choices : List String}

theorem actual (layout : Layout xs h) (ok : fails choices xs v = true) :
    v ≠ .undef ∧ ∃ text, validate choices text = .rangeError ∧
      ∀ id, Strings.Coerced (ops id) h v .string Range.codec.asText (.normal text,h) := by
  unfold fails at ok
  split at ok
  next obj =>
    subst v
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨(fun e => by cases e),joined xs,ok.2,coerced layout ok.1.1 ok.1.2⟩
  next =>
    obtain ⟨ne,t,converted,no⟩ := Range.outside ok
    refine ⟨ne,t,no,?_⟩
    intro id
    cases v with
    | primitive d => exact .value (x:=.primitive d) rfl converted
    | symbol | object => cases converted

theorem failed (domain : memberChoices .display x.name = some choices)
    (ready : admitted .display x = true)
    (layout : Layout xs h) (bag : h.node i = some o) (data : Data x o v)
    (bad : fails choices xs v = true) : Throws x h i v := by
  obtain ⟨ne,t,no,converted⟩ := actual layout bad
  have prior := data.read bag layout.quiet (Bool.and_eq_true_iff.mp ready).2 Coercion.reject
  refine ⟨fun box => site.object box _ _,prior,⟨_,t,domain,converted,rejected no⟩,?_⟩
  intro id
  obtain ⟨cs,lookup,_,error⟩ :=
    selected ready Coercion.reject bag data layout.quiet ne
      (ops:=ops id) (c:=.normal t) (t:=h) (converted id)
  cases Option.some.inj (lookup.symm.trans domain)
  rw [error]
  change some (Completion.normal (validate _ t),h) = _
  rw [no]

end JsProof.Objects.Intl.Options.Vector
