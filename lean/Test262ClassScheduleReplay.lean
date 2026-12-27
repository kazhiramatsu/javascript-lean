import Test262ClassScheduleObserve

/-!
Repeated construction reuses precisely the captured keys. An intervening
variable update, observation or destructive descriptor test can change
the heap but cannot replace a saved class or rerun its key expressions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSchedule
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Classes.Fields (Scalar)
open ClassStatic (blank)

def record (m : Machine) (name : String) :=
  m.classes.find? (fun c => decide (c.name = name))

variable {m n r z : Machine} {name dest other : String} {d : Declaration} {a : Action}
  {xs : List Action}

theorem Declared.recorded (ok : Declared m d n) :
    ∃ parent cls h ps w t, m.prepare d = some (parent,cls,h) ∧
      Captured plain eval h d.items ps w ∧
      Filled init cls.ctor w (selected true ps) t ∧
      record n d.name = some ⟨d.name,cls,parent,ps⟩ := by
  obtain ⟨parent,cls,h,ps,w,t,prepared,keys,stat,rfl⟩ := ok
  refine ⟨parent,cls,h,ps,w,t,prepared,keys,stat,?_⟩
  unfold record Machine.remember
  rw [List.find?_cons]
  dsimp only
  rw [decide_eq_true (Eq.refl d.name)]

theorem Constructed.used (ok : Constructed m dest name n) :
    n.classes = m.classes ∧
    ∃ b id h t, record m name = some b ∧ Allocation b m.heap id h ∧
      Filled init id h (selected false b.pending) t ∧ put t dest (.object id) = n.heap := by
  obtain ⟨_,b,id,h,t,find,made,effects,rfl⟩ := ok
  obtain ⟨_,hit,done⟩ := unpack find
  obtain ⟨_,_,done⟩ := unpack done
  cases done
  exact ⟨rfl,b,id,h,t,hit,made,effects,rfl⟩

theorem Step.preserves (ok : Step m a n) (no : a.declares = false) : n.classes = m.classes := by
  cases a with
  | define _ => cases no
  | store _ _ _ | same _ _ | own _ _ _ _ => obtain ⟨_,rfl⟩ := ok;rfl
  | make _ _ => exact (Constructed.used ok).1
  | verify _ => obtain ⟨_,_,rfl⟩ := ok;rfl
  | parent =>
    change m.base = some n at ok
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
    obtain ⟨_,_,done⟩ := unpack ok
    cases done
    rfl

theorem Executes.preserves (ok : Executes m xs n) (no : xs.any Action.declares = false) :
    n.classes = m.classes := by
  induction ok with
  | done => rfl
  | next step _ ih =>
    rw [List.any_cons,Bool.or_eq_false_iff] at no
    exact (ih no.2).trans (step.preserves no.1)

theorem repeated (first : Constructed m dest name n) (between : Executes n xs r)
    (no : xs.any Action.declares = false) (second : Constructed r other name z) :
    ∃ b i h t j u w, record m name = some b ∧
      Allocation b m.heap i h ∧ Filled init i h (selected false b.pending) t ∧
      Allocation b r.heap j u ∧ Filled init j u (selected false b.pending) w ∧
      put t dest (.object i) = n.heap ∧ put w other (.object j) = z.heap := by
  obtain ⟨same,b,i,h,t,found,left,ran,result⟩ := first.used
  obtain ⟨_,b',j,u,w,found',right,ran',result'⟩ := second.used
  unfold record at found'
  rw [between.preserves no,same] at found'
  cases Option.some.inj (found.symm.trans found')
  exact ⟨b,i,h,t,j,u,w,found,left,ran,right,ran',result,result'⟩
end JsProof.Test262.ClassSchedule
