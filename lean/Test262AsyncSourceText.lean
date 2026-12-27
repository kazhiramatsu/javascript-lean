import Test262AsyncSourceTextClass

/-!
Only the exact sameValue branch of nativeFunctionMatcher.js is admitted. The source-only profile is independent of permissions to compile strings. Dynamic creation has its own policy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSourceText
inductive Policy where
  | source | dynamic
  deriving Lean.ToExpr, DecidableEq

def Definition.dynamicCode : Definition → Bool
  | .dynamic _ => true
  | _ => false

def hasDynamic : List Binding → Bool
  | [] => false
  | b :: bs => b.value.dynamicCode || hasDynamic bs

def policy (p : Program) : Policy :=
  if hasDynamic p.definitions then .dynamic else .source

def checkFor (required : Policy) (p : Program) : Bool :=
  decide (policy p = required) && check p

def Pass (required : Policy) (strict : Bool) (effective : String) : Prop :=
  ∃ stream p, LexedWith lexAll strict effective stream ∧ parse stream = some p ∧
    policy p = required ∧ Success p

theorem pass {src header body : String} {stream : Stream} {p : Program} {required : Policy}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok stream) (read : parse stream = some p)
    (ok : checkFor required p = true) (strict : Bool) :
    Pass required strict (script strict src) := by
  rw [checkFor,Bool.and_eq_true,decide_eq_true_iff,check_iff] at ok
  exact ⟨stream,p,lexedWith lexAll bind comment tokens strict,read,ok⟩

theorem Pass.replay {required strict effective} (h : Pass required strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      checkFor required p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,by rw [checkFor,Bool.and_eq_true,decide_eq_true_iff,check_iff]; exact ok⟩

theorem Pass.observed {required strict effective} (h : Pass required strict effective) :
    ∃ header body ts p, effective = script strict (header ++ body) ∧
      headerOK header = true ∧ Negative.ascii (bytes body) = true ∧
      Scanned false (bytes body) ts ∧ ts.render = (bytes body).map Char.toNat ∧
      parse ts = some p ∧ policy p = required ∧
      p.definitions.isEmpty = false ∧ p.definitions.length = p.checks.length ∧
      Observed p.definitions p.checks ∧
      ∀ a ∈ p.checks, ∃ b ∈ p.definitions, b.name = a.name ∧
        b.value.available = true ∧ b.value.source.length = a.expected.length ∧
        ∀ i, Values.Text.unitAt b.value.source i = Values.Text.unitAt a.expected i := by
  obtain ⟨ts,p,⟨header,body,bind,comment,lex⟩,read,mode,nonempty,ok⟩ := h
  obtain ⟨ascii,scan,lossless⟩ := lex_lossless lex
  exact ⟨header,body,ts,p,bind,comment,ascii,scan,lossless,read,mode,nonempty,ok.counts,ok,
    fun _ seen => ok.each seen⟩

theorem hasDynamic_member {bs : List Binding} {b : Binding}
    (member : b ∈ bs) (hd : hasDynamic bs = false) : b.value.dynamicCode = false := by
  induction bs with
  | nil => cases member
  | cons head rest ih =>
    rw [hasDynamic,Bool.or_eq_false_iff] at hd
    cases List.mem_cons.mp member with
    | inl eq => rw [eq];exact hd.1
    | inr later => exact ih later hd.2

theorem source_policy {p : Program} (mode : policy p = .source) {b : Binding}
    (member : b ∈ p.definitions) : b.value.dynamicCode = false := by
  unfold policy at mode
  cases hd : hasDynamic p.definitions with
  | true => rw [hd] at mode; cases mode
  | false => exact hasDynamic_member member hd

end JsProof.Test262.AsyncSourceText
