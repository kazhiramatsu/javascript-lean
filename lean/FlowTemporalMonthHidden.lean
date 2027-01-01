import FlowTemporalMonthScript

/-!
Normal exhaustion in the original profile observes the last result
object and old slots but leaves the symbol supply unrestricted. Thus the
equivalence at file level cannot be read as equivalence for all outputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


def alternate (t : World S) := {t with symbol := t.symbol + 1}

theorem changed_outer (h : Outer strict p r e w f t) :
    Outer strict p r e w f (alternate t) := by
  obtain ⟨i,x,y,u,j,a,b,mid,c,d,z,start,opened,one,left,two,right,last⟩ := h
  exact ⟨i,x,y,u,j,a,b,mid,c,d,z,start,opened,one,left,two,right,last⟩

theorem changed_end (h : EndState strict p r e w f t) :
    EndState strict p r e w f (alternate t) :=
  ⟨h.vars,h.locals,h.monthValue,h.lexical,h.assigned,h.daysArray,h.kept⟩

theorem changed_post (h : Post strict p r w o f t) :
    Post strict p r w o f (alternate t) := by
  obtain ⟨start,decl,locals,turns,last,lexical,ext⟩ := h
  exact ⟨start,decl,locals,changed_outer turns,changed_end last,lexical,ext⟩

theorem hidden_output (strict : Bool) (live : Live r p w) (fresh : New o)
    (ok : Bounds p) (left : All p p.a) (right : All p p.b) :
    ∃ f t u, t.heap = u.heap ∧ t ≠ u ∧ Eval strict p r w o f t ∧
      Post strict p r w o f t ∧ Post strict p r w o f u ∧
      ∀ era call hooks, ¬ Flow.Counter.Trace (program strict p r era call hooks)
        (⟨o,[]⟩,w) () (f,u) := by
  obtain ⟨f,t,ran,post⟩ := canonical strict live fresh ok left right
  have ne : t ≠ alternate t := fun eq => Nat.succ_ne_self _ (congrArg World.symbol eq.symm)
  refine ⟨f,t,alternate t,rfl,ne,ran,post,changed_post post,?_⟩
  intro era call hooks other
  exact ne (Prod.mk.inj (Flow.Counter.unique (ran era call hooks) other).2).2

end JsProof.Test262.TemporalMonthComposition
