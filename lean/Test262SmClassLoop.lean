import Test262SmClassLoopRepeat

/-!
One symbolic loop proof for every nonempty admitted bound. The observable completion is undefined after an assertion and the last fresh object after a successful new expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLoop
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Classes.Derived (Answer State Why ErrorKind Exit)

open SmIntrinsicError (Kind Checked Ready next)
open TryCatch (World)


def Final (e : Expect) (s : Snapshot) : Prop :=
  match e with
  | .result => ∃ i, s.last = .object i ∧ s.frame.env.h.node i = some plain ∧
      s.frame.env.h.nodes.length = i+1
  | .throws _ _ => s.last = .undef

theorem lastStep {p i s} (hit : Step p i s) : Final p.expect (s.next p.body) := by
  have kind := hit.exact
  have v := hit.evaluated.receiver
  have fresh := hit.evaluated.fresh
  have len := hit.evaluated.length
  unfold Snapshot.next
  simp only [answer,v]
  generalize b : p.body = body at kind fresh len ⊢
  generalize e : p.expect = expected at kind ⊢
  cases expected <;> cases body <;> first
    | rfl
    | exact ⟨_,rfl,(fresh rfl).2,len⟩
    | cases kind

theorem Steps.last {p i n s t} (ok : Steps p i n s t) (nonempty : 0 < n) : Final p.expect t := by
  induction ok with
  | stop => cases nonempty
  | @more i s k t _ call rest ih =>
    cases k with
    | zero =>
      have base : ∀ {j u w}, Steps p j 0 u w → w = u := by
        intro j u w h; cases h;rfl
      rw [base rest];exact lastStep call
    | succ => exact ih (Nat.zero_lt_succ _)

def approved (p : Program) : Bool :=
  decide (0 < p.bound ∧ p.bound ≤ 2^53) && decide (errorOf p.body = p.expect.error)

def Runs (p : Program) :=
  (0 < p.bound ∧ p.bound ≤ 2^53) ∧ ∃ t, Steps p 0 p.bound beginLoop t ∧ Final p.expect t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨bounds,ok⟩
    obtain ⟨t,steps⟩ := repeated bounds.2 ok p.bound (Nat.zero_add _) valid
    exact ⟨bounds,t,steps,steps.last bounds.1⟩
  · rintro ⟨bound,t,steps,_⟩
    refine ⟨bound,?_⟩
    have found : ∀ {i n s t}, Steps p i n s t → 0 < n → errorOf p.body = p.expect.error := by
      intro i n s t ok nz
      cases ok with
      | stop => cases nz
      | more _ hit _ => exact hit.exact
    exact found steps bound.1

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassLoop
