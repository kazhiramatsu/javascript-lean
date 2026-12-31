import Test262SmMethodGrammarPhase

/-!
The wrapper calls Function with a single string argument and checks SyntaxError. Each diagnosed failure requires a successful scan. The theorem recovers either unbalanced delimiters or an offending token. Every checked failure allocates a distinct error and preserves the earlier heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodGrammar
open Values (Text)
open JsProof.Test262.Runtime (Tokens Token Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded repack)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)

def Fault (s : Text) :=
  ∃ t, scan s = some t ∧ Scanned s t ∧ ¬ Possible t

def rejected (s : Text) :=
  match scan s with
  | none => false
  | some t => !candidate t

theorem rejected_iff {s} : rejected s = true ↔ Fault s := by
  constructor
  · unfold rejected
    cases ok : scan s with
    | none => intro bad; cases bad
    | some t =>
      intro bad
      refine ⟨t,ok,scanned ok,?_⟩
      intro yes
      change (!candidate t) = true at bad
      rw [candidate_iff.mpr yes] at bad
      cases bad
  · rintro ⟨t,ok,_,neg⟩
    unfold rejected
    rw [ok]
    change (!candidate t) = true
    cases c : candidate t with
    | false => rfl
    | true => exact False.elim (neg (candidate_iff.mp c))

theorem Fault.witness {s} (hit : Fault s) :
    ∃ t, Scanned s t ∧ ((¬ Matched [] t []) ∨ Offending .start t) := by
  obtain ⟨t,_,seen,no⟩ := hit
  refine ⟨t,seen,exclusion ?_⟩
  cases c : candidate t with
  | false => rfl
  | true => exact False.elim (no (candidate_iff.mp c))

def helper := take [.word "function",.word "syntaxError",.lp,.word "script",.rp,.lc,
  .word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.word "function",
  .lp,.rp,.lc,.word "Function",.lp,.word "script",.rp,.semi,.rc,.rp,.semi,.rc]

def one (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.word "syntaxError",.lp] t)
  pure (s,← take [.rp,.semi] t)

def series : Nat → Tokens → Option (List Text × Tokens)
  | 0,t => some ([],t)
  | n+1,t => do
    let (s,u) ← one t
    let (xs,v) ← series n u
    pure (s::xs,v)

theorem size {k t xs u} (ok : series k t = some (xs,u)) : xs.length = k := by
  induction k generalizing t xs with
  | zero => cases ok; rfl
  | succ k ih =>
    rw [series] at ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,hit,done⟩ := unpack ok
    cases done
    exact congrArg Nat.succ (ih hit)

inductive Errors : List Text → World → World → Prop
  | done : Errors [] h h
  | more : Fault s → Checked .syntax h t → Errors ss t z → Errors (s::ss) h z

theorem errors_iff {ss h} (ready : Ready h) :
    ss.all rejected = true ↔ ∃ t, Errors ss h t ∧ Ready t := by
  constructor
  · induction ss generalizing h with
    | nil => intro _;exact ⟨_,.done,ready⟩
    | cons s ss ih =>
      intro ok
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨t,rest,last⟩ := ih (ready.after .syntax) b
      exact ⟨t,.more (rejected_iff.mp a) (ready.checked _) rest,last⟩
  · rintro ⟨t,steps,last⟩
    clear ready last
    induction steps with
    | done => rfl
    | more bad _ _ ih => exact Bool.and_eq_true_iff.mpr ⟨rejected_iff.mpr bad,ih⟩

theorem Errors.effects {ss h t} (trace : Errors ss h t) :
    t.nodes.length = h.nodes.length + ss.length ∧ t.extra = h.extra ∧
    (∀ i o, h.node i = some o → t.node i = some o) ∧ (∀ s ∈ ss, Fault s) := by
  induction trace with
  | done => exact ⟨rfl,rfl,fun _ _ e => e,fun _ hit => by cases hit⟩
  | more bad check _ ih =>
    obtain ⟨x,a,b⟩ := check.effects
    obtain ⟨y,c,d,e⟩ := ih
    refine ⟨?_,c.trans a,fun i o q => d i o (b i o q),?_⟩
    · rw [y,x,List.length_cons,Nat.succ_add]
      rfl
    · intro s hit
      cases hit with
      | head => exact bad
      | tail _ seen => exact e _ seen

end JsProof.Test262.SmMethodGrammar
