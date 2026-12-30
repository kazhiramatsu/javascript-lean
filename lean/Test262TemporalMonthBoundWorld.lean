import Test262TemporalMonthBoundRead

/-!
A RangeError trace resolves the static method, evaluates fresh
property bags in argument order and catches the new error through the
prototype's constructor property. The semantic cause is required by
each caller of this allocation lemma.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthBound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric allRead)
open Objects.Intl
open GeneratorMeta (ascii key)

variable {S : Type} {r : Realm} {w t : World S} {s : Civil.System}
  {c : Code} {mode : Mode} {fs : Enumerate.Fields}

def bag (r : Realm) := TagOrder.table (some r.objectProto)

def LiteralObject (r : Realm) (w : World S) (fs : Enumerate.Fields) (t : World S) :=
  let i := w.heap.nodes.length
  w.heap.node i = none ∧ t = w.push (bag r fs) none ∧
    t.heap.node i = some (bag r fs) ∧ t.internal i = none ∧ allRead t.heap i fs

theorem literal (r : Realm) (w : World S) (ok : TagOrder.ordinary fs) :
    ∃ t, LiteralObject r w fs t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,ex⟩ := w.push_state (bag r fs) none
  refine ⟨_,⟨fresh,rfl,node,slot,?_⟩,ex⟩
  intro entry mem
  exact IntrinsicOwn.reads (w:=true) (e:=true) (c:=true) node
    ((TagOrder.keys (some r.objectProto) ok).2 entry mem)

def OptionsObject (r : Realm) (w : World S) (mode : Mode) (u : World S) :=
  if mode = .implicit then u = w else LiteralObject r w mode.options u

theorem option (r : Realm) (w : World S) (mode : Mode) :
    ∃ t, OptionsObject r w mode t ∧ w.extendsHeap t := by
  unfold OptionsObject
  by_cases h : mode = .implicit
  · exact ⟨w,by rw [ite_eq_left h],World.unchanged w⟩
  · have ok : TagOrder.ordinary mode.options := by cases mode <;> decide
    obtain ⟨t,opts,ex⟩ := literal r w ok
    exact ⟨t,by rw [ite_eq_right h]; exact opts,ex⟩

def CaughtTrace (strict : Bool) (r : Realm) (w : World S) (fs : Enumerate.Fields)
    (mode : Mode) (t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn site.target ∧
    ∃ u v, LiteralObject r w fs u ∧ OptionsObject r u mode v ∧ TemporalInvalid.Caught r v t

theorem allocateError (strict : Bool) (live : Live r site w) (mode : Mode)
    (ok : TagOrder.ordinary fs) : ∃ t, CaughtTrace strict r w fs mode t ∧ w.extendsHeap t := by
  obtain ⟨u,data,e⟩ := literal r w ok
  obtain ⟨v,opts,f⟩ := option r u mode
  have kept := World.append e f
  obtain ⟨t,error,g⟩ := TemporalInvalid.caught (live.preserved kept)
  exact ⟨t,⟨live.resolved strict,u,v,data,opts,error⟩,World.append kept g⟩

end JsProof.Test262.TemporalMonthBound
