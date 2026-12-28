import ObjectRegExpNeutralGroup
import Test262RegExpStatementRenderingPrint
import Test262RegExpRecompileDisplay

/-! Compare two deterministic implementations of EscapeRegExpPattern
on a checked, closed input domain. The grouped rendering changes no
flags or captures. It preserves the matcher for every subject and starting position. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpReplacementRendering
open Objects
open RegExpContext (Literal)
open RegExpRecompile (Machine)
open RegExpDisplay (Original Render)
open RegExpStatementRendering (valid admitted policy)

def compact : Render := RegExpStatementRendering.direct
def grouped : Render := fun x => [40,63,58] ++ x.pattern ++ [41]

def alternate (q : Literal) : Literal := ⟨q.rule.grouped,q.flags⟩

def same (p q : Literal) :=
  p.flags = q.flags ∧ Objects.RegExpContext.Equivalent p.rule q.rule

def validPair (x : Original) (p : Literal) :=
  valid compact x p && valid grouped x (alternate p)

structure Pair (x : Original) (p : Literal) : Prop where
  direct : RegExpQuotation.Admitted same (policy compact) x p p
  other : RegExpQuotation.Admitted same (policy grouped) x p (alternate p)
  distinct : compact x ≠ grouped x

theorem paired (ok : validPair x p = true) : Pair x p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have one := admitted a
  have two := admitted b
  refine ⟨⟨one.source,one.program,one.parsed,rfl,.refl _⟩,
    ⟨two.source,two.program,two.parsed,rfl,Objects.RegExpContext.neutral _⟩,?_⟩
  intro eq
  have size := congrArg List.length eq
  change x.pattern.length = ([40,63,58] ++ x.pattern ++ [41]).length at size
  rw [List.length_append,List.length_append] at size
  have lt : x.pattern.length < 3+x.pattern.length+1 :=
    Nat.lt_succ_of_le (Nat.le_add_left _ _)
  exact (Nat.ne_of_lt lt) size

theorem same_run (ok : Pair x p) {S : Type} (ops : RegExpUnit.Ops S) (h : Heap S)
    (i : ObjectId) (s : Values.Text) :
    ((policy compact).parse ((policy compact).program x)).bind
        (fun q => Objects.RegExpContext.run ops q.rule h i s) =
    ((policy grouped).parse ((policy grouped).program x)).bind
        (fun q => Objects.RegExpContext.run ops q.rule h i s) := by
  rw [ok.direct.parsed,ok.other.parsed]
  exact ok.other.agrees.2.run ops h i s

def admits (m : Machine) (i : ObjectId) :=
  match m.slots i with
  | some ⟨s,f,.units code⟩ => validPair ⟨s,f⟩ ⟨code,f⟩
  | _ => false

def Admits (m : Machine) (i : ObjectId) :=
  ∃ s f code, m.slots i = some ⟨s,f,.units code⟩ ∧ Pair ⟨s,f⟩ ⟨code,f⟩

theorem attested (ok : admits m i = true) : Admits m i := by
  unfold admits at ok
  split at ok
  next _ _ _ slot => exact ⟨_,_,_,slot,paired ok⟩
  next => cases ok

end JsProof.Test262.RegExpReplacementRendering
