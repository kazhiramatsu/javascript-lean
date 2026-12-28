import Test262RegExpPairEditionIndices

/-! An actual exec call, including the explicit assignment, method
lookup, conversions, matcher, strict write, allocation and d decoration.
The specialized computation is justified by the ordinary chosen match. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPairEdition
open Objects
open StringScripts (World)
open RegExpSteps (ops)
open RegExpPair (Position Interior locateAt locate_iff)
open RegExpUnicode (Edition)
open RegExpUnicodeExec (Invoked)
open RegExpCursor (Prepared prepare prepared create)

structure Reply where
  receiver : ObjectId
  result : ObjectId
  position : Position
  heap : World

def invoke (book : Edition) (p : Input) (h : World) : Option Reply := do
  let (c,u) := create p.source h
  let t ← prepare u c.id p.op
  let (_,v) ← enter p c.id t
  let mark ← locateAt p.subject p.first
  let (j,w) ← finish book p mark c.id v
  return ⟨c.id,j,mark,w⟩

def InvokedAt (book : Edition) (p : Input) (h : World) (r : Reply) :=
  ∃ u t n v w, create p.source h = (p.context r.receiver,u) ∧
    h.node r.receiver = none ∧ Prepared u r.receiver p.op t ∧ Entered p r.receiver t n v ∧
    Interior p.subject p.first r.position ∧ Finished book p r.position r.receiver v r.result r.heap ∧
    Invoked book (p.context r.receiver) t p.subject (.normal (some r.result),w) ∧
    Decorated book p r.position r.result w r.heap

theorem witnessed (entry : Entered p i t n v) (mark : Interior p.subject p.first x)
    (ok : Finished book p x i v j h) :
    ∃ w, Invoked book (p.context i) t p.subject (.normal (some j),w) ∧
      Decorated book p x j w h := by
  obtain ⟨w,committed,extra⟩ := ok
  obtain ⟨a,z,b,coerce,read,number⟩ := entry.converted
  have selected := RegExpUnicode.search_iff.mp (mark.selected entry.start book)
  have inOrder : RegExpUnicode.forward (some (x.hit p.subject book p.group)) = true := by
    apply decide_eq_true
    cases book
    · exact Nat.le_succ _
    · exact Nat.le_add_right _ _
  exact ⟨w,⟨entry.resolved,.normal coerce ⟨entry.allowed,.normal read
    (.normal number ⟨_,selected,inOrder,committed⟩)⟩⟩,extra⟩

theorem invoked (ok : invoke book p h = some r) : InvokedAt book p h r := by
  unfold invoke at ok
  generalize made : create p.source h = fresh at ok
  obtain ⟨c,u⟩ := fresh
  obtain ⟨t,assignment,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨n,v⟩,ready,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨x,inside,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,w⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have init := RegExpCursor.allocated p.source h
  rw [made] at init
  have same : c = p.context c.id := by
    obtain ⟨i,code⟩ := c
    exact congrArg (RegExpCursor.Context.mk i) init.2.2
  obtain ⟨z,actual,extra⟩ := witnessed (entered ready) (locate_iff.mp inside) (finished ran)
  exact ⟨u,t,n,v,z,made.trans (congrArg (fun ctx => (ctx,u)) same),init.1,
    prepared assignment,entered ready,locate_iff.mp inside,finished ran,actual,extra⟩

end JsProof.Test262.RegExpPairEdition
