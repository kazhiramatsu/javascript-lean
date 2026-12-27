import ObjectBoxing

/-!
Fresh primitive wrappers keep the original primitive, including signed
zeros and symbol identity. Object arguments alias their inputs. Only
a nullish Object.prototype.valueOf can reach the TypeError completion.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Boxing

def Boxable : Value → Prop
  | .object _ | .primitive .null | .primitive .undef => False
  | .primitive (.text units) =>
    units.length ≤ 4294967295 ∧ units.all (fun u => u < 65536) = true
  | _ => True

def Standard : Mode → Prop
  | .derived _ => False
  | _ => True

variable {S : Type} {r : Realm S} {h : Heap S} {mode : Mode} {v : Value} {out : Trace S}

structure New (h : Heap S) (o : Object) (i : ObjectId) (t : Heap S) : Prop where
  id : i = h.nodes.length
  fresh : h.node i = none
  shape : t.node i = some o
  kept : ∀ j old, h.node j = some old → t.node j = some old

theorem allocated_new (h : Heap S) (proto : ObjectId) :
    New h (blank proto) h.nodes.length (allocated h proto).heap ∧
    (allocated h proto).heap.extra = h.extra :=
  ⟨⟨rfl,h.allocate_fresh (blank proto),h.node_allocate (blank proto),
    fun _ _ hit => Heap.allocate_preserves hit (blank proto)⟩,rfl⟩

theorem wrapper_exists (r : Realm S) (ok : Boxable v) :
    ∃ o, Assign.wrapper r.wrapperPrototype v = some o := by
  cases v with
  | object _ => cases ok
  | symbol _ => exact ⟨_,rfl⟩
  | primitive input =>
    cases input with
    | null | undef => cases ok
    | text units =>
      rw [Boxable] at ok
      rw [Assign.wrapper,ite_eq_left ok]
      exact ⟨_,rfl⟩
    | _ => exact ⟨_,rfl⟩

theorem requests_box (r : Realm S) (ok : Boxable v) (direct : Standard mode) :
    fresh r mode v = none ∧ Assign.toObject v = Assign.ask (.box v) := by
  have branch : Boxing.direct r.objectPrototype v = none ∧
      Assign.toObject v = Assign.ask (.box v) := by
    cases v with
    | object _ => cases ok
    | symbol _ => exact ⟨rfl,rfl⟩
    | primitive x =>
      cases x with
      | null | undef => cases ok
      | _ => exact ⟨rfl,rfl⟩
  cases mode with
  | derived _ => cases direct
  | valueOf => exact ⟨rfl,branch.2⟩
  | _ => exact branch

theorem wrapped (r : Realm S) (h : Heap S) (ok : Boxable v) (direct : Standard mode) :
    ∃ o i t, Assign.wrapper r.wrapperPrototype v = some o ∧
      run r h mode v = some ⟨.normal i,t,[.box v (.normal i)]⟩ ∧
      New h o i t ∧ t.extra = r.remember h.extra i v := by
  obtain ⟨o,built⟩ := wrapper_exists r ok
  obtain ⟨branch,ask⟩ := requests_box r ok direct
  let t := {(h.allocate o).2 with extra := r.remember h.extra h.nodes.length v}
  refine ⟨o,h.nodes.length,t,built,?_,?_,rfl⟩
  · rw [run,branch]
    dsimp only
    rw [ask,Assign.ask,Assign.Plan.run,Assign.Request.invoke]
    have step : r.ops.box h v = some (.normal h.nodes.length,t) := by
      change Assign.freshBox _ _ _ _ = _
      rw [Assign.freshBox,built]
      rfl
    rw [step]
    rfl
  · exact ⟨rfl,h.allocate_fresh o,h.node_allocate o,fun _ _ hit => Heap.allocate_preserves hit o⟩

theorem fresh_twice {i j : ObjectId} {t u : Heap S} {a b : Object}
    (left : New h a i t) (right : New t b j u) : i ≠ j := by
  intro eq
  have conflict := left.shape
  rw [eq,right.fresh] at conflict
  cases conflict

theorem wrapped_distinct (r : Realm S) (h : Heap S) (ok : Boxable v)
    (mode1 mode2 : Mode) (a : Standard mode1) (b : Standard mode2) :
    ∃ i t j u, run r h mode1 v = some ⟨.normal i,t,[.box v (.normal i)]⟩ ∧
      run r t mode2 v = some ⟨.normal j,u,[.box v (.normal j)]⟩ ∧ i ≠ j := by
  obtain ⟨_,i,t,_,one,left,_⟩ := wrapped r h ok a
  obtain ⟨_,j,u,_,two,right,_⟩ := wrapped r t ok b
  exact ⟨i,t,j,u,one,two,fresh_twice left right⟩

def InDomain (v : Value) : Prop :=
  Boxable v ∨ (v = .undef ∨ v = .primitive .null) ∨ ∃ i, v = .object i

theorem error_iff (domain : InDomain v) (ran : run r h mode v = some out) :
    out.result = .typeError ↔ mode = .valueOf ∧ (v = .undef ∨ v = .primitive .null) := by
  constructor
  · intro err
    have standard : Standard mode := by
      cases mode with
      | derived _ => cases ran; cases err
      | _ => trivial
    rcases domain with box | isNull | ⟨i,rfl⟩
    · obtain ⟨_,_,_,_,hit,_⟩ := wrapped r h box standard
      rw [hit] at ran
      cases ran
      cases err
    · refine ⟨?_,isNull⟩
      cases mode with
      | valueOf => rfl
      | derived _ => cases standard
      | call => rw [(nullish r h isNull).1] at ran; cases ran; cases err
      | construct => rw [(nullish r h isNull).2.1] at ran; cases ran; cases err
    · cases mode <;> cases ran <;> cases err
  · rintro ⟨rfl,isNull⟩
    rw [(nullish r h isNull).2.2] at ran
    cases ran
    rfl

end JsProof.Objects.Boxing
