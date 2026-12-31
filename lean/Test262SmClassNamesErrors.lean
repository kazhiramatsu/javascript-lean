import Test262SmClassNamesPhase

/-!
Each Function invocation consumes one cooked string. A rejected string has an offending token or a delimiter mismatch. Fresh syntax errors preserve the preceding harness heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Values (Text)
open JsProof.Test262.Runtime (Tokens Token Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded repack)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
namespace Dynamic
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


end Dynamic

end JsProof.Test262.SmClassNames
