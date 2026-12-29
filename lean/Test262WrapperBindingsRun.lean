import Test262WrapperBindingsTrace

/-! One heap and one environment are threaded through all statements.
No callbacks can observe a hoisted binding before initialization, and
each read is dominated by the immediately preceding var assignment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperBindings
open Objects
open BoxedBrand (World Reads)
open WrapperInheritance (Made initial pristine create)

abbrev Program := List Command

inductive Steps : World → Env → Program → World → Env → Prop where
  | done : Steps h e [] h e
  | next (c : Command) :
    Reads h 1 c.wrapper.family.name c.wrapper.ctor →
    Converted h c.wrapper c.arg c.stored u →
    Reads u c.wrapper.ctor "prototype" c.wrapper.proto →
    create u c.wrapper c.stored = (i,t) →
    Made u c.wrapper c.stored i t →
    Seen c t ((c.name,i)::e) i →
    Steps t ((c.name,i)::e) cs final names →
    Steps h e (c::cs) final names

def check (p : Program) : Bool := p.all Command.check

def Runs (h : World) (e : Env) (p : Program) :=
  ∃ final names, Steps h e p final names ∧ Ready final

theorem runs {p : Program} (ok : check p = true) {h : World} (start : Ready h) (e : Env) :
    Runs h e p := by
  induction p generalizing h e with
  | nil => exact ⟨h,e,.done,start⟩
  | cons c cs ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨allowed,pass⟩ := Bool.and_eq_true_iff.mp step
    obtain ⟨u,converted,mid,valid⟩ := converted start allowed
    obtain ⟨i,t,eq,made⟩ : ∃ i t, create u c.wrapper c.stored = (i,t) ∧
        Made u c.wrapper c.stored i t := ⟨_,_,rfl,WrapperInheritance.created u _ _ valid⟩
    have ready := retained mid made.fresh
    obtain ⟨final,names,tail,last⟩ := ih rest ready ((c.name,i)::e)
    refine ⟨final,names,.next c ?_ converted ?_ eq made (seen e ready made pass) tail,last⟩
    · have node := start 1 WrapperInheritance.globalNode rfl
      intro call
      exact ⟨_,.own (d := BoxedBrand.link c.wrapper.ctor) node
        (by cases c.wrapper <;> rfl),.data⟩
    · have node := mid _ _ (pristine c.wrapper).ctorNode
      exact fun _ =>
        ⟨_,.own (d := .data (.object c.wrapper.proto) false false false) node rfl,.data⟩

def Verified (p : Program) := Runs initial [] p

theorem verified {p : Program} (ok : check p = true) : Verified p := runs ok ready []

end JsProof.Test262.WrapperBindings
