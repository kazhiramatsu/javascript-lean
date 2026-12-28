import LinkedLaws
import LinkedMapLaws

/-!
Lift a complete contract inventory to the actual entry declaration,
then transport an entry violation back to an array of length one.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Linked

/-- Kernel-check the identity of the unary obligation and its target,
including the one-way nature of the ordinary array entry. -/
def Attached (g : Graph) : Prop :=
  match g.mapping with
  | none => True
  | some m =>
    g.entryPoints = [m.name] ∧ g.program.head? = some m.point ∧
      lookup g.program m.name = some m.point ∧
      ∃ callback, DenseMap.Resolved g.program m callback

/-- Quantify over source-level inputs. Only the map declaration uses
arrays. Ordinary functions retain their original M1 contracts. -/
def Obligations (g : Graph) : Prop :=
  match g.mapping with
  | none => ∀ f ∈ g.program, Valid g.program f
  | some m =>
    (∃ callback, DenseMap.Resolved g.program m callback ∧
      DenseMap.Correct g.program m callback) ∧
    ∀ f ∈ g.program, f = m.point ∨ Valid g.program f

def SourceVerified (raw : String) :=
  ∃ g, Bound raw g ∧ Attached g ∧ Obligations g

variable {g : Graph} {raw : String} {m : Mapping} {v : Violation}

theorem liftContracts (a : Attached g) :
    (∀ f ∈ g.program, Valid g.program f) ↔ Obligations g := by
  unfold Attached at a
  unfold Obligations
  cases h : g.mapping with
  | none => exact Iff.rfl
  | some m =>
    rw [h] at a
    obtain ⟨_,_,point,callback,resolved⟩ := a
    constructor
    · intro all
      have valid := all _ (List.mem_of_find?_eq_some point)
      exact ⟨⟨callback,resolved,DenseMap.lift resolved valid⟩,fun f mem => Or.inr (all f mem)⟩
    · rintro ⟨⟨fn,r,ok⟩,others⟩ f mem
      rcases others f mem with eq | valid
      · subst f; exact DenseMap.reflect r ok
      · exact valid

theorem source_iff (b : Bound raw g) (a : Attached g) :
    SourceVerified raw ↔ Verified raw := by
  constructor
  · rintro ⟨q,h,shape,ok⟩
    exact ⟨q,h,(liftContracts shape).mpr ok⟩
  · rintro ⟨q,h,ok⟩
    cases unique b h
    exact ⟨g,b,a,(liftContracts a).mp ok⟩

theorem mapBoundary (b : Bound raw g) (ok : SourceVerified raw) (entry : g.mapping = some m) :
    ∃ f, DenseMap.Resolved g.program m f ∧ DenseMap.Correct g.program m f ∧
      ∀ x : Value, x.kind = m.kind → Admits f [x] := by
  obtain ⟨q,h,a,post⟩ := ok
  cases unique b h
  unfold Obligations at post
  rw [entry] at post
  obtain ⟨⟨f,r,c⟩,_⟩ := post
  exact ⟨f,r,c,fun _ kind => DenseMap.covered (DenseMap.reflect r c) r kind⟩

/-- Give a concrete array witness for a call violation detected in the
pointwise execution of the mapped entry. The violating invocation can
also occur inside the callback. -/
def BadElement (p : Program) (m : Mapping) (v : Violation) : Prop :=
  ∃ f x out tr, DenseMap.Resolved p m f ∧ v.args = [x] ∧ x.kind = m.kind ∧
    DenseMap.Walk p f [x] 0 [x] out [⟨0,x,tr⟩] ∧
    (⟨v.target,v.actual⟩ : Invocation) ∈ tr ∧ ¬ Allowed p ⟨v.target,v.actual⟩

theorem badElement (a : Attached g) (entry : g.mapping = some m)
    (root : v.caller = m.name) (failed : Violated g v) : BadElement g.program m v := by
  unfold Attached at a
  rw [entry] at a
  obtain ⟨_,_,point,callback,resolved⟩ := a
  obtain ⟨fn,target,out,tr,w⟩ := failed
  have same := w.caller
  rw [root,point] at same
  cases Option.some.inj same
  obtain ⟨x,e,h⟩ := DenseMap.unary (m := m) w.admitted.1
  have ran := sound w.execution
  rw [e] at ran
  refine ⟨callback,x,_,tr,resolved,e,h,DenseMap.single resolved ran,seen w.present,?_⟩
  unfold Allowed
  dsimp
  rw [w.callee]
  intro accepted
  have no := w.rejected.symm.trans (show Admits target v.actual from accepted).2
  cases no

/-- The report wraps a normal scalar result in a singleton array.
An exception propagates and never produces a partial array. The
observed output violates the array postcondition on this input. -/
def BadResult (p : Program) (m : Mapping) (args : Args) (actual : Completion) : Prop :=
  ∃ f x tr, DenseMap.Resolved p m f ∧ args = [x] ∧ x.kind = m.kind ∧
    DenseMap.Walk p f [x] 0 [x] (DenseMap.singletonOutput actual) [⟨0,x,tr⟩] ∧
    ¬ ∃ ys, DenseMap.singletonOutput actual = .normal ys ∧
      DenseMap.Matches p m 0 [x] ys [⟨0,x,tr⟩]

private theorem firstClaim {p fs : Program} {f : Function} {t : Ticket} {ts : List Ticket}
    (head : fs.head? = some f) (all : Inventory p fs (t::ts)) : Claim p f t := by
  cases all with
  | cons claim _ =>
    cases Option.some.inj head
    exact claim

theorem badResult {t : Ticket} {ts : List Ticket} {actual : Completion}
    (a : Attached g) (entry : g.mapping = some m)
    (all : Inventory g.program g.program (t::ts)) (bad : t.answer = .refuted actual) :
    BadResult g.program m t.sample actual := by
  unfold Attached at a
  rw [entry] at a
  obtain ⟨_,head,_,callback,resolved⟩ := a
  have result := (firstClaim head all).2.2.2
  rw [bad] at result
  obtain ⟨pre,⟨tr,ran⟩,mismatch⟩ := result.1
  obtain ⟨x,e,kind⟩ := DenseMap.unary (m := m) pre.1
  rw [e] at ran mismatch
  refine ⟨callback,x,tr,resolved,e,kind,DenseMap.single resolved ran,?_⟩
  rintro ⟨ys,out,post⟩
  cases actual with
  | rangeError => cases out
  | ret y =>
    change DenseMap.Output.normal [y] = .normal ys at out
    cases out
    cases post with
    | item value _ _ =>
      apply mismatch
      change (interpret [x] m.post).map Completion.ret = _
      rw [value]
      rfl

end JsProof.Linked
