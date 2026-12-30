import Test262SmClassEvalPath

/-!
Each normal expression returns the actual current receiver. Equality assertions sequence both expressions in evaluation order, permitting a super call on the left to initialize a later read on the right.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


def applyExpr (e : Expr) (s : Activation) : Option (Nat × Activation) := do
  let leaf ← focus 16 e
  let (.normal (.object v),t) := execute leaf s | none
  pure (v,t)

def Stable (s t : Activation) (i : Nat) :=
  t.frame.self = some i ∧ t.errors = s.errors ∧
  match s.frame.self with
  | some prior => prior = i ∧ t.frame.env.h = s.frame.env.h
  | none => i = s.frame.env.h.nodes.length ∧
    t.frame.env.h = (s.frame.env.h.allocate (instanceObj s)).2

theorem stable {s : Activation} {l i t}
    (ran : execute l s = (.normal (.object i),t)) : Stable s t i := by
  cases old : s.frame.self with
  | none =>
    cases l with
    | superThenRead =>
      rw [super_then_read old] at ran
      cases ran
      exact ⟨rfl,rfl,by rw [old];exact ⟨rfl,rfl⟩⟩
    | superCall =>
      change bindNow s = _ at ran
      rw [(initialize_once old).2.2] at ran
      cases ran
      exact ⟨rfl,rfl,by rw [old];exact ⟨rfl,rfl⟩⟩
    | read => rw [execute,(before old false).2] at ran;cases ran
    | typeofThis => rw [execute,(before old true).2] at ran;cases ran
  | some j =>
    cases l with
    | read =>
      change self false s = _ at ran
      rw [(after old).2.1] at ran
      cases ran
      exact ⟨old,rfl,by rw [old];exact ⟨rfl,rfl⟩⟩
    | typeofThis => rw [execute,(after old).2.2] at ran;cases ran
    | superCall => rw [execute,(initialize_twice old).2.2] at ran;cases ran
    | superThenRead => rw [repeat_read old] at ran;cases ran

structure Yielded (e : Expr) (s : Activation) (i : Nat) (t : Activation) : Prop where
  parsed : ∃ l, Path 16 e l ∧ execute l s = (.normal (.object i),t)
  actual : evaluate 16 e s = some (.normal (.object i),t)
  receiver : Stable s t i

theorem apply_iff {e s i t} : applyExpr e s = some (i,t) ↔ Yielded e s i t := by
  constructor
  · intro ok
    obtain ⟨l,parsed,hit⟩ := unpack ok
    have path := focus_iff.mp parsed
    cases ran : execute l s with
    | mk c u =>
      rw [ran] at hit
      cases c with
      | normal v =>
        cases v with
        | object id =>
          cases hit
          exact ⟨⟨l,path,ran⟩,(path.equivalent s).trans (congrArg some ran),stable ran⟩
        | _ => cases hit
      | _ => cases hit
  · rintro ⟨⟨l,path,ran⟩,_⟩
    refine repack (focus_iff.mpr path) ?_
    rw [ran];rfl

def statement (s : Activation) : Command → Option Activation
  | .expression e => do
    let (_,t) ← applyExpr e s
    pure t
  | .same left right => do
    let (i,u) ← applyExpr left s
    let (j,t) ← applyExpr right u
    guard (i = j)
    pure {t with frame:=t.frame.note (.same (.object i) (.object j))}

inductive Did (s : Activation) : Command → Activation → Prop where
  | evaluate : Yielded e s i t → Did s (.expression e) t
  | same : Yielded a s i u → Yielded b u i t →
    Properties.same (.object i) (.object i) = true →
    Did s (.same a b) {t with frame:=t.frame.note (.same (.object i) (.object i))}

theorem statement_iff {s c t} : statement s c = some t ↔ Did s c t := by
  constructor
  · intro ok
    cases c with
    | expression =>
      obtain ⟨⟨i,u⟩,read,hit⟩ := unpack ok
      cases hit
      exact .evaluate (apply_iff.mp read)
    | same a b =>
      obtain ⟨⟨i,u⟩,first,h⟩ := unpack ok
      obtain ⟨⟨j,z⟩,second,h2⟩ := unpack h
      obtain ⟨_,yes,done⟩ := unpack h2
      cases ScopeEval.allowed yes
      cases done
      exact .same (apply_iff.mp first) (apply_iff.mp second) ((Properties.same_iff _ _).mpr rfl)
  · intro hit
    cases hit with
    | evaluate read => exact repack (apply_iff.mpr read) rfl
    | same a b _ =>
      refine repack (apply_iff.mpr a) (repack (apply_iff.mpr b) (repack (x:=()) ?_ rfl))
      simp only [guard,↓reduceIte];rfl

def run (s : Activation) : List Command → Option Activation
  | [] => some s
  | c::cs => do run (← statement s c) cs

inductive Commands : Activation → List Command → Activation → Prop where
  | done : Commands s [] s
  | step : Did s c u → Commands u cs t → Commands s (c::cs) t

theorem run_iff {s cs t} : run s cs = some t ↔ Commands s cs t := by
  induction cs generalizing s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨_,a,b⟩ := unpack ok
      exact .step (statement_iff.mp a) (ih.mp b)
    · intro ok
      cases ok with
      | step a b => exact repack (statement_iff.mpr a) (ih.mpr b)

theorem Commands.preserved {s cs t} (seq : Commands s cs t) : t.errors = s.errors := by
  induction seq with
  | done => rfl
  | step one _ ih =>
    rw [ih]
    cases one with
    | evaluate e => exact e.receiver.2.1
    | same a b _ => exact b.receiver.2.1.trans a.receiver.2.1

end JsProof.Test262.SmClassEval
