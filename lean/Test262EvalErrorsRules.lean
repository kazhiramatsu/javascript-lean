import Test262EvalErrorsRead

/-! §19.2.1.1. Syntax failure precedes declaration instantiation. Keep
the checked reason, the complete decoded input and its effective strictness.
A parse failure of this verifier alone cannot produce a caught exception. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.EvalErrors
open Values Negative DescriptorScripts

variable {p : Program} {strict : Bool} {q : Rule}

def Tokenized (p : Program) (ts : Bindings.Tokens) : Prop :=
  p.text.all (fun n => n < 128) = true ∧
    (Bindings.window (p.text.length+1) p.input).1 = ts ∧
    (Bindings.window (p.text.length+1) p.input).2.rest = []

theorem tokenized_iff {ts : Bindings.Tokens} : Inner.scan p = some ts ↔ Tokenized p ts := by
  unfold Inner.scan Tokenized
  rw [guard_then]
  generalize Bindings.window (p.text.length + 1) p.input = out
  obtain ⟨xs,suffix⟩ := out
  change (_ ∧ (do guard suffix.rest.isEmpty; some xs) = some ts) ↔
    _ ∧ xs = ts ∧ suffix.rest = []
  rw [guard_then,List.isEmpty_iff,Option.some.injEq,and_comm (a := suffix.rest = [])]

def Explains (p : Program) (strict : Bool) (q : Rule) : Prop :=
  ∃ ts localMode qs, Tokenized p ts ∧ Inner.decode ts = some (localMode,qs) ∧
    q ∈ qs ∧ ¬ Rule.Permitted (p.caller strict || localMode) q

theorem explained (ok : Inner.reason p strict = some q) : Explains p strict q := by
  obtain ⟨ts,scanned,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨⟨directive,facts⟩,read,bad⟩ := Objects.Assign.bind_some_iff.mp rest
  exact ⟨_,_,_,tokenized_iff.mp scanned,read,first_bad bad⟩

theorem Explains.incompatible (ok : Explains p strict q) {ts : Bindings.Tokens}
    {localMode : Bool} {qs : Facts} (seen : Tokenized p ts)
    (decoded : Inner.decode ts = some (localMode,qs))
    (legal : ∀ rule ∈ qs, Rule.Permitted (p.caller strict || localMode) rule) : False := by
  obtain ⟨xs,m,facts,read,inner,occurs,bad⟩ := ok
  cases read.2.1.symm.trans seen.2.1
  cases Option.some.inj (inner.symm.trans decoded)
  exact bad (legal _ occurs)

theorem strict_caller (p : Program) (directive : Bool) : (p.caller true || directive) = true := rfl

theorem strict_inner (p : Program) (strict : Bool) : (p.caller strict || true) = true :=
  Bool.or_true _

theorem strict_callback (p : Program) (strict : Bool) (localMode : Bool)
    (explicit : p.callbackDirective = true) : (p.caller strict || localMode) = true := by
  rw [Program.caller,explicit,Bool.or_true]; rfl

theorem leftover_blocks (extra :
    (Bindings.window (p.text.length+1) p.input).2.rest ≠ []) (strict : Bool) :
    Inner.reason p strict = none := by
  cases ans : Inner.reason p strict with
  | none => rfl
  | some why =>
    obtain ⟨_,_,_,scan,_⟩ := explained ans
    exact False.elim (extra scan.2.2)

def Completes (strict helper : Bool) (p : Program) : Prop :=
  helper = false ∧ ∃ reason, Explains p strict reason

theorem checked_reason {m : Modes} {helper : Bool} (ok : check m helper p = true)
    (strict : Bool) (required : m.includes strict = true) :
    helper = false ∧ ∃ q, Inner.reason p strict = some q := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨none,sloppy⟩,exactMode⟩ := ok
  have present : (Inner.reason p strict).isSome = true := by
    cases strict
    · rw [required] at sloppy; exact sloppy
    · rw [required] at exactMode; exact exactMode
  cases observed : Inner.reason p strict with
  | none => rw [observed] at present; cases present
  | some q => exact ⟨none,q,rfl⟩

end JsProof.Test262.EvalErrors
