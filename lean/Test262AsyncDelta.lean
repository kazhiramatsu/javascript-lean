import Test262PromiseFrame
import Test262AsyncTrace

/-! Observable changes over an arbitrary starting runtime. Globals are
    persistent bindings with the most recent write at the head. The two
    host fields are tied to their actual ordered events, even on paths
    which later reject or resume a finally block. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async

def notifications : List Event → List Value
  | [] => []
  | .done v :: tail => v :: notifications tail
  | _ :: tail => notifications tail

def passed : List Event → Bool
  | [] => true
  | .check ok :: tail => ok && passed tail
  | _ :: tail => passed tail

theorem notifications_append (xs ys : List Event) :
    notifications (xs ++ ys) = notifications xs ++ notifications ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,notifications,ih]

theorem passed_append (xs ys : List Event) :
    passed (xs ++ ys) = (passed xs && passed ys) := by
  induction xs with
  | nil => simp only [List.nil_append,passed,Bool.true_and]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,passed,ih,Bool.and_assoc]

theorem no_failed_check {xs : List Event} (h : passed xs = true) :
    Event.check false ∉ xs := by
  induction xs with
  | nil => intro impossible; cases impossible
  | cons x xs ih =>
    intro mem
    cases mem with
    | head => cases h
    | tail _ mem =>
      apply ih _ mem
      cases x with
      | check ok => cases ok <;> first | exact h | cases h
      | _ => exact h

abbrev Writes := List (String × Value)

def Writes.latest (writes : Writes) (name : String) : Option Value :=
  (writes.find? (fun p => p.1 == name)).map Prod.snd

theorem Writes.latest_append (a b : Writes) (name : String) :
    Writes.latest (a ++ b) name =
      match Writes.latest a name with
      | some x => some x
      | none => Writes.latest b name := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append]
    unfold Writes.latest
    rw [List.find?_cons,List.find?_cons]
    cases x.1 == name with
    | true => rfl
    | false => exact ih

theorem Runtime.read_after {s t : Runtime} {writes : Writes}
    (eq : t.globals = writes ++ s.globals) (name : String) :
    t.read name =
      match Writes.latest writes name with
      | some x => some x
      | none => s.read name := by
  change Writes.latest t.globals name = _
  rw [eq,Writes.latest_append]
  rfl

theorem Runtime.unchanged {s t : Runtime} {writes : Writes} {name : String}
    (eq : t.globals = writes ++ s.globals) (other : Writes.latest writes name = none) :
    t.read name = s.read name := by
  rw [read_after eq,other]

structure Effects (s t : Runtime) : Prop where
  objects : s.nextObject ≤ t.nextObject
  bindings : ∃ writes, t.globals = writes ++ s.globals
  events : ∃ delta, t.trace = s.trace ++ delta ∧
    t.reports = s.reports ++ notifications delta ∧ t.checks = (s.checks && passed delta)

structure Segment (s t : Runtime) : Prop extends Effects s t where
  tasks : Local s.promises t.promises

variable {s t u : Runtime}

theorem Effects.refl (s : Runtime) : Effects s s :=
  ⟨Nat.le_refl _,⟨[],rfl⟩,
    ⟨[],(List.append_nil _).symm,(List.append_nil _).symm,(Bool.and_true _).symm⟩⟩

theorem Effects.trans (a : Effects s t) (b : Effects t u) : Effects s u := by
  obtain ⟨w,earlier⟩ := a.bindings
  obtain ⟨v,later⟩ := b.bindings
  obtain ⟨x,tr,r,c⟩ := a.events
  obtain ⟨y,tr',r',c'⟩ := b.events
  refine ⟨Nat.le_trans a.objects b.objects,⟨v ++ w,?_⟩,⟨x ++ y,?_,?_,?_⟩⟩
  · rw [later,earlier,List.append_assoc]
  · rw [tr',tr,List.append_assoc]
  · rw [r',r,List.append_assoc,notifications_append]
  · rw [c',c,Bool.and_assoc,passed_append]

theorem Effects.drop (s : Runtime) : Effects s s.dropHead :=
  ⟨Nat.le_refl _,⟨[],rfl⟩,(Effects.refl s).events⟩

theorem Effects.observed (h : Effects {} t) :
    t.reports = notifications t.trace ∧ t.checks = passed t.trace := by
  obtain ⟨delta,tr,r,c⟩ := h.events
  change t.trace = delta at tr
  change t.reports = notifications delta at r
  change t.checks = (true && passed delta) at c
  rw [Bool.true_and] at c
  rw [tr]
  exact ⟨r,c⟩

theorem Effects.no_erasure (h : Effects s t) (bad : s.checks = false) :
    t.checks = false := by
  obtain ⟨delta,_,_,c⟩ := h.events
  rw [c,bad]
  rfl

theorem Effects.no_duplicate {m : Main} (h : Effects s t) (ok : Accepted m t) :
    s.reports.length ≤ 1 := by
  obtain ⟨delta,_,r,_⟩ := h.events
  have once := ok.one_done
  rw [r,List.length_append] at once
  rw [← once]
  exact Nat.le_add_right _ _

theorem Segment.refl (s : Runtime) : Segment s s := ⟨Effects.refl s,Local.refl _⟩

theorem Segment.trans (a : Segment s t) (b : Segment t u) : Segment s u :=
  ⟨a.toEffects.trans b.toEffects,a.tasks.trans b.tasks⟩

theorem Segment.tasksOnly {ps : State Reaction} (s : Runtime) (h : Local s.promises ps) :
    Segment s { s with promises := ps } :=
  ⟨⟨Nat.le_refl _,⟨[],rfl⟩,(Effects.refl s).events⟩,h⟩

theorem Segment.bindVar (s : Runtime) (name : String) (v : Value) :
    Segment s (s.bindVar name v) :=
  ⟨⟨Nat.le_refl _,⟨[(name,v)],rfl⟩,(Effects.refl s).events⟩,Local.refl _⟩

theorem Segment.object (s : Runtime) :
    Segment s { s with nextObject := s.nextObject+1 } :=
  ⟨⟨Nat.le_succ _,⟨[],rfl⟩,(Effects.refl s).events⟩,Local.refl _⟩

theorem Segment.report (s : Runtime) (v : Value) : Segment s (s.report v) :=
  ⟨⟨Nat.le_refl _,⟨[],rfl⟩,⟨[.done v],rfl,rfl,(Bool.and_true _).symm⟩⟩,Local.refl _⟩

theorem Segment.push (s : Runtime) (e : Event)
    (silent : notifications [e] = []) (ok : passed [e] = true) :
    Segment s (s.push e) := by
  refine ⟨⟨Nat.le_refl _,⟨[],rfl⟩,⟨[e],rfl,?_,?_⟩⟩,Local.refl _⟩
  · rw [silent,List.append_nil]; rfl
  · rw [ok,Bool.and_true]; rfl

theorem Segment.check (s : Runtime) (ok : Bool) :
    Segment s { (s.push (.check ok)) with checks := s.checks && ok } := by
  refine ⟨⟨Nat.le_refl _,⟨[],rfl⟩,⟨[.check ok],rfl,(List.append_nil _).symm,?_⟩⟩,Local.refl _⟩
  change (s.checks && ok) = (s.checks && (ok && true))
  rw [Bool.and_true]

theorem Segment.failure (s : Runtime) :
    Segment s { (s.push (.check false)) with nextObject := s.nextObject+1, checks := false } :=
  ⟨⟨Nat.le_succ _,⟨[],rfl⟩,
    ⟨[.check false],rfl,(List.append_nil _).symm,(Bool.and_false _).symm⟩⟩,Local.refl _⟩

theorem Segment.alloc (s : Runtime) : Segment s s.alloc :=
  tasksOnly s (Local.alloc _)

theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a,rfl,h⟩

theorem Segment.settle {id : Nat} {r : Outcome} (h : s.settle id r = some t) :
    Segment s t := by
  unfold Runtime.settle at h
  obtain ⟨_,task,h⟩ := bind_some h
  cases h
  exact tasksOnly s (Local.settle task)

theorem Segment.subscribe {id : Nat} {k : Reaction} (h : s.subscribe id k = some t) :
    Segment s t := by
  unfold Runtime.subscribe at h
  obtain ⟨_,task,h⟩ := bind_some h
  cases h
  exact tasksOnly s (Local.subscribe task)

end JsProof.Test262.Async
