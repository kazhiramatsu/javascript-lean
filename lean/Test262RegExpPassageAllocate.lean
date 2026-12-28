import ObjectRegExpPassageChain
import Test262RegExpSweepBindings
import Test262RegExpSetSite

/-! Literal creation is independent of the expected counter. The
pattern grammar is the ordinary non-Unicode parser used by exec.
Restrict the flags to a single g and check capture-array capacity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPassage
open Objects
open Values (Text)
open RegExpSteps (ops)
open RegExpModifier (initial)
open RegExpSetSite (Literal Language Entered createRx)
open RegExpCore (Code)
open RegExpSweep (Live)

def compile (s f : Text) : Option Code := do
  guard (f = [103])
  let cs ← RegExpFault.ascii s
  guard (!cs.isEmpty && cs.length ≤ 512 && cs.all (fun c => 32 ≤ c.toNat && c.toNat < 127))
  let (q,n,[]) ← RegExpSyntax.expression false cs.length .empty 0 cs | none
  guard (n = q.slots.length ∧ n < Arrays.maxLength)
  return ⟨q,n,true,false,false⟩

def language : Language Code :=
  ⟨compile,RegExpCore.supported,RegExpCore.run ops,RegExpCore.Executed ops,RegExpCore.run_iff⟩

structure Eligible (p : Code) : Prop where
  global : p.global = true
  free : p.sticky = false
  exact : p.fold = false
  slots : p.captures < Arrays.maxLength

theorem eligible (ok : compile s f = some p) :
    Eligible p ∧ f = [103] ∧ p.captures = p.pattern.slots.length ∧
    ∃ cs, cs.map Char.toNat = s ∧
      RegExpSyntax.expression false cs.length .empty 0 cs = some (p.pattern,p.captures,[]) := by
  obtain ⟨_,flags,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨cs,ascii,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨q,n,tail⟩,parsed,rest⟩ := Assign.bind_some_iff.mp rest
  cases tail with
  | cons => cases rest
  | nil =>
    obtain ⟨_,bound,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have form : f = [103] := by
      by_cases eq : f = [103]
      · exact eq
      · rw [guard,ite_eq_right eq] at flags;cases flags
    have limit : n = q.slots.length ∧ n < Arrays.maxLength := by
      by_cases test : n = q.slots.length ∧ n < Arrays.maxLength
      · exact test
      · rw [guard,ite_eq_right test] at bound;cases bound
    exact ⟨⟨rfl,rfl,rfl,limit.2⟩,form,limit.1,cs,(RegExpFault.exact_input ascii).1,parsed⟩

def ready (x : Literal) (p : Code) :=
  RegExpModifier.canEnter initial.heap x.source && decide (compile x.pattern x.flags = some p)

theorem allocated (ok : ready x p = true) :
    Eligible p ∧ ∃ i u, Entered language initial x p i u ∧ Live u.heap i 0 := by
  obtain ⟨fresh,test⟩ := Bool.and_eq_true_iff.mp ok
  have parsed := of_decide_eq_true test
  have make : createRx language initial x = some (p,StringFlags.create initial x.flags) := by
    unfold createRx
    rw [ite_eq_left fresh]
    change (compile x.pattern x.flags).bind _ = _
    rw [parsed];rfl
  have fact := RegExpSetSite.entered make
  exact ⟨(eligible parsed).1,_,_,fact,fact.frame,fact.fresh,fact.receiver⟩

end JsProof.Test262.RegExpPassage
