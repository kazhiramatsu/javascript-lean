import Test262BranchSyntaxEvalText

/-!
Direct eval receives the cooked UTF-16 string. WhiteSpace and LineTerminator are both valid here. A separator is mandatory between typeof and a bare identifier. The checked grammar consumes the complete eval string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSpacing
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open BranchSyntaxEval (space skip skip_gap)
open AnnexProperty (allowed permit)

inductive Term where
  | infinity | bound | group
  deriving Lean.ToExpr

def strip : Text → Text → Option Text
  | [],xs => some xs
  | _::_,[] => none
  | a::as',x::xs => if Nat.beq a x then strip as' xs else none

theorem strips (a b : Text) : strip a (a ++ b) = some b := by
  induction a with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,strip,ite_eq_left (Nat.beq_refl c),ih]

theorem stripped {a b rest} (ok : strip a b = some rest) : b = a ++ rest := by
  induction a generalizing b with
  | nil => exact Option.some.inj ok
  | cons c cs ih =>
    cases b with
    | nil => cases ok
    | cons d ds =>
      rw [strip] at ok
      split at ok
      next eq =>
        cases Nat.eq_of_beq_eq_true eq
        rw [ih ok,List.cons_append]
      next => cases ok

def beginNumber := ascii "Number["
def infinityKey := ascii "\"POSITIVE_INFINITY\""
def startVar := ascii "var x = 0; typeof"

def bracket (a b : Text) := beginNumber ++ (a ++ (infinityKey ++ (b ++ [93])))
def binding (a : Text) := startVar ++ (a ++ [120])

def readBracket (s : Text) : Option Term := do
  let a ← strip beginNumber s
  let b ← strip infinityKey (skip a)
  guard (skip b = [93])
  pure .infinity

def readBinding (s : Text) : Option Term := do
  let c::gap ← strip startVar s | none
  guard (space c)
  guard (skip gap = [120])
  pure .bound

def decode : Text → Option Term
  | 78::t => readBracket (78::t)
  | 118::t => readBinding (118::t)
  | s => if s = ascii "typeof(0)" then some .group else none

theorem bracket_gaps {a b : Text} (before : a.all space = true)
    (after : b.all space = true) : decode (bracket a b) = some .infinity := by
  change readBracket (bracket a b) = _
  unfold readBracket bracket
  refine repack (strips _ _) ?_
  rw [skip_gap before]
  change (strip infinityKey (infinityKey ++ (b ++ [93])) >>= _) = _
  refine repack (strips _ _) ?_
  rw [skip_gap after]
  rfl

theorem binding_gap {a : Text} (gap : a.all space = true) (nonempty : a ≠ []) :
    decode (binding a) = some .bound := by
  change readBinding (binding a) = _
  unfold readBinding binding
  refine repack (strips _ _) ?_
  cases a with
  | nil => exact (nonempty rfl).elim
  | cons c cs =>
    rw [List.all_cons,Bool.and_eq_true] at gap
    refine repack (permit gap.1) ?_
    have done : skip (cs ++ [120]) = [120] := skip_gap gap.2 [120]
    exact repack (permit done) rfl

theorem grouped : decode (ascii "typeof(0)") = some .group := rfl
theorem joined : decode (binding []) = none := rfl

theorem leading {s t} (ok : skip s = t) :
    ∃ gap : Text, gap.all space = true ∧ s = gap ++ t := by
  induction s with
  | nil => exact ⟨[],rfl,ok⟩
  | cons c cs ih =>
    rw [skip] at ok
    split at ok
    next yes =>
      obtain ⟨a,q,e⟩ := ih ok
      exact ⟨c::a,by rw [List.all_cons,yes,q];rfl,by rw [e,List.cons_append]⟩
    next => exact ⟨[],rfl,ok⟩

theorem bracket_exact {s term} (ok : readBracket s = some term) :
    term = .infinity ∧ ∃ a b, a.all space = true ∧ b.all space = true ∧ s = bracket a b := by
  obtain ⟨f,head,ok⟩ := unpack ok
  obtain ⟨g,k,ok⟩ := unpack ok
  obtain ⟨_,tail,ok⟩ := unpack ok
  cases ok
  obtain ⟨a,p,left⟩ := leading (stripped k)
  obtain ⟨b,q,right⟩ := leading (allowed tail)
  exact ⟨rfl,a,b,p,q,by rw [stripped head,left,right];rfl⟩

theorem binding_exact {s term} (ok : readBinding s = some term) :
    term = .bound ∧ ∃ a, a.all space = true ∧ a ≠ [] ∧ s = binding a := by
  obtain ⟨l,head,ok⟩ := unpack ok
  cases l with
  | nil => cases ok
  | cons c cs =>
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,tail,ok⟩ := unpack ok
    cases ok
    obtain ⟨a,p,last⟩ := leading (allowed tail)
    exact ⟨rfl,c::a,by rw [List.all_cons,allowed first,p]; rfl,
      (fun bad => nomatch bad),by rw [stripped head,last];rfl⟩

inductive Spelling : Text → Term → Prop
  | bracket (a b : Text) (before : a.all space = true) (after : b.all space = true) :
      Spelling (EvalSpacing.bracket a b) .infinity
  | binding (a : Text) (gap : a.all space = true) (nonempty : a ≠ []) :
      Spelling (EvalSpacing.binding a) .bound
  | group : Spelling (ascii "typeof(0)") .group

theorem decode_iff : decode s = some t ↔ Spelling s t := by
  constructor
  · intro ok
    unfold decode at ok
    split at ok
    next =>
      obtain ⟨rfl,a,b,p,q,e⟩ := bracket_exact ok
      rw [e]; exact .bracket _ _ p q
    next =>
      obtain ⟨rfl,a,p,q,e⟩ := binding_exact ok
      rw [e]; exact .binding _ p q
    next =>
      split at ok
      next eq => cases ok; rw [eq]; exact .group
      next => cases ok
  · intro ok
    cases ok with
    | bracket _ _ p q => exact bracket_gaps p q
    | binding _ p q => exact binding_gap p q
    | group => exact grouped

end JsProof.Test262.EvalSpacing
