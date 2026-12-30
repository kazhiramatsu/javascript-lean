import Test262AnnexEscapeHooksCalls

/-!
The ordinary sequence reads log after each call. Resetting obj and log before every row makes the earlier unreachable object irrelevant. The other assertions inspect the exact return value or the exception constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscapeHooks
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open AnnexEscape (Native Signature signature)
open Assignments (ascii)

inductive Expect where
  | typeError
  | testError
  | text (s : Text)
  | log (s : Text)
  deriving Repr, Lean.ToExpr

def Expect.accepts : Expect → Output → Bool
  | .typeError,(.typeError,_) => true
  | .testError,(.throwValue (.object i),h) =>
    match Objects.get deny h i (key "constructor") (.object i) 2 with
    | some (.normal (.object 2),_) => true
    | _ => false
  | .text t,(.normal s,_) => decide (s = t)
  | .log t,(.normal _,h) => decide (h.extra.log = t)
  | _,_ => false

def check (k : Native) (x : Input) (e : Expect) : Bool :=
  match invoke k x with
  | none => false
  | some out => e.accepts out

def Checked (k : Native) (x : Input) (e : Expect) :=
  ∃ out, Invocation k x out ∧ e.accepts out = true

theorem check_iff : check k x e = true ↔ Checked k x e := by
  constructor
  · intro h
    cases eq : invoke k x with
    | none => rw [check,eq] at h; contradiction
    | some out =>
      rw [check,eq] at h
      exact ⟨out,invoke_iff.mp eq,h⟩
  · rintro ⟨_,run,yes⟩
    rw [check,invoke_iff.mpr run]
    exact yes

theorem Checked.exact (a : Checked k x e) (run : Invocation k x out) :
    e.accepts out = true := by
  obtain ⟨_,other,eq⟩ := a
  rw [run.deterministic other]
  exact eq

theorem Checked.log (a : Checked k (.order m) (.log s)) : m.log = s :=
  of_decide_eq_true (a.exact (order k m).1)

theorem Checked.result (a : Checked k (.exotic u v (some s)) (.text t)) :
    AnnexEscape.Call k s t := by
  obtain ⟨_,run,ok⟩ := a
  cases run with
  | symbolOrObject _ | thrown _ => contradiction
  | @value r h t' first codec =>
    have coerce : Strings.toText (ops (.exotic u v (some s))) (initial (.exotic u v (some s)))
        (.object 4) = some (.normal r,h) := Strings.coerce_iff.mpr first
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none).map
      (fun z => (z,record (initial (.exotic u v (some s))) .exotic)) = _ at coerce
    split at coerce
    next =>
      cases coerce
      have same : t' = t := of_decide_eq_true ok
      cases same
      exact codec
    next => cases coerce

inductive Program where
  | one (k : Native) (x : Input) (e : Expect)
  | sequence (k : Native) (a b c : Text)
  deriving Repr, Lean.ToExpr

def Program.kind : Program → Native
  | .one k .. | .sequence k .. => k

def approved : Program → Bool
  | .one k x e => check k x e
  | .sequence k a b c =>
    check k (.order .string) (.log a) && check k (.order .skip) (.log b) &&
    check k (.order .retry) (.log c)

inductive Runs : Program → Prop where
  | one : Checked k x e → Runs (.one k x e)
  | sequence : Checked k (.order .string) (.log a) → Checked k (.order .skip) (.log b) →
      Checked k (.order .retry) (.log c) → Runs (.sequence k a b c)

theorem approved_iff : approved p = true ↔ Runs p := by
  constructor
  · cases p with
    | one _ _ _ => exact fun ok => .one (check_iff.mp ok)
    | sequence _ _ _ _ =>
      rw [approved,Bool.and_eq_true,Bool.and_eq_true,check_iff,check_iff,check_iff]
      exact fun h => .sequence h.1.1 h.1.2 h.2
  · intro run
    cases run with
    | one h => exact check_iff.mpr h
    | sequence a b c =>
      rw [approved,Bool.and_eq_true,Bool.and_eq_true,check_iff,check_iff,check_iff]
      exact ⟨⟨a,b⟩,c⟩

theorem sequence_iff : Runs (.sequence k a b c) ↔
    a = ascii "toString" ∧ b = ascii "valueOf" ∧ c = ascii "toStringvalueOf" := by
  constructor
  · intro ok
    cases ok with | sequence x y z => exact ⟨x.log.symm,y.log.symm,z.log.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact .sequence ⟨_,(order k .string).1,rfl⟩ ⟨_,(order k .skip).1,rfl⟩
      ⟨_,(order k .retry).1,rfl⟩

end JsProof.Test262.AnnexEscapeHooks
