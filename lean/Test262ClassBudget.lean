import Test262Class

/- More call depth cannot change an observed completion or its heap. The
   executable check can therefore use a small proposal without introducing
   a depth-dependent success or a spurious thrown exception. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

def Extends {A : Type} (a b : Option A) : Prop :=
  ∀ x, a = some x → b = some x

theorem Extends.same {A : Type} (a : Option A) : Extends a a :=
  fun _ h => h

theorem Extends.bind {A B : Type} {a b : Option A} {f g : A → Option B}
    (first : Extends a b) (thenDo : ∀ x, Extends (f x) (g x)) :
    Extends (a >>= f) (b >>= g) := by
  intro y h
  cases a with
  | none => cases h
  | some x =>
    rw [first x rfl]
    exact thenDo x y h

theorem Extends.after {A B : Type} {a b : Option (Outcome Memory A)}
    {f g : A → Store → Option (Outcome Memory B)} (first : Extends a b)
    (thenDo : ∀ x h, Extends (f x h) (g x h)) :
    Extends (a >>= fun o => o.bind f) (b >>= fun o => o.bind g) := by
  apply Extends.bind first
  rintro ⟨c,h⟩
  cases c with
  | normal x => exact thenDo x h
  | typeError | throwValue => exact Extends.same _

def Preserves (f g : Apply) : Prop :=
  ∀ id receiver arg h, Extends (f id receiver arg h) (g id receiver arg h)

theorem Preserves.action {f g : Apply} (more : Preserves f g)
    (h : Store) (k : Frame) (a : Action) :
    Extends (perform f h k a) (perform g h k a) := by
  cases a with
  | value | scale | capture | raiseHarness | raiseType | raisePrimitive => exact Extends.same _
  | publicCall name =>
    apply Extends.bind (Extends.same (publicMethod h k.receiver name))
    exact fun id => more id _ _ _
  | read base label =>
    simp only [perform,privateRead]
    cases findSlot h (k.address base label) with
    | none => exact Extends.same _
    | some slot =>
      cases slot with
      | getter | accessor => exact more _ _ _ _
      | field | method | setter => exact Extends.same _
  | write base label rhs =>
    simp only [perform,privateWrite]
    cases findSlot h (k.address base label) with
    | none => exact Extends.same _
    | some slot =>
      cases slot with
      | setter | accessor => exact Extends.bind (more _ _ _ _) (fun _ => Extends.same _)
      | field | method | getter => exact Extends.same _
  | call base label arg =>
    simp only [perform,privateCall]
    cases findSlot h (k.address base label) with
    | none => exact Extends.same _
    | some slot =>
      cases slot with
      | getter | accessor => exact Extends.bind (more _ _ _ _) (fun _ => Extends.same _)
      | method => exact more _ _ _ _
      | field | setter => exact Extends.same _

theorem Preserves.body {f g : Apply} (more : Preserves f g)
    (h : Store) (k : Frame) (b : Body) :
    Extends (bodyRun f h k b) (bodyRun g h k b) := by
  unfold bodyRun
  cases b.effect with
  | none => exact more.action h k b.result
  | some a => exact Extends.after (more.action h k a) (fun _ next => more.action next k b.result)

theorem depth_add (n extra : Nat) : Preserves (applyCode n) (applyCode (n + extra)) := by
  induction n with
  | zero =>
    intro id receiver arg h out hit
    cases hit
  | succ n ih =>
    intro id receiver arg h
    rw [Nat.succ_add]
    exact Extends.bind (Extends.same (lookup id h.extra.functions))
      (fun code => ih.body h ⟨code.owner,receiver,arg⟩ code.body)

theorem Preserves.fields {f g : Apply} (more : Preserves f g)
    (o owner : ObjectId) (h : Store) (fields : List Field) :
    Extends (initFields f o owner h fields) (initFields g o owner h fields) := by
  induction fields generalizing h with
  | nil => exact Extends.same _
  | cons field rest ih =>
    rw [initFields,initFields]
    refine Extends.after (more.action _ _ _) ?_
    intro v next
    exact Extends.after (Extends.same (defineField o owner field v next)) (fun _ final => ih final)

theorem Preserves.layer {f g : Apply} (more : Preserves f g)
    (o : ObjectId) (h : Store) (layer : Layer) :
    Extends (initLayer f o h layer) (initLayer g o h layer) := by
  unfold initLayer
  cases addMethods o layer.owner h layer.methods with
  | mk c next =>
    cases c with
    | normal => exact more.fields o layer.owner next layer.fields
    | typeError | throwValue => exact Extends.same _

theorem Preserves.layers {f g : Apply} (more : Preserves f g)
    (o : ObjectId) (h : Store) (layers : List Layer) :
    Extends (initializeAll f o h layers) (initializeAll g o h layers) := by
  induction layers generalizing h with
  | nil => exact Extends.same _
  | cons layer rest ih =>
    rw [initializeAll,initializeAll]
    exact Extends.after (more.layer o h layer) (fun _ next => ih next)

theorem Preserves.construction {f g : Apply} (more : Preserves f g)
    (h : Store) (name : String) : Extends (construct f h name) (construct g h name) := by
  unfold construct
  refine Extends.bind (Extends.same _) ?_
  intro cls
  exact Extends.bind (more.layers _ _ cls.layers) (fun _ => Extends.same _)

theorem Preserves.declare {f g : Apply} (more : Preserves f g)
    (h : Store) (c : ClassDecl) : Extends (declare f h c) (declare g h c) := by
  unfold Classes.declare
  cases c.parent
  all_goals
    refine Extends.bind (Extends.same _) ?_
    intro parent
    refine Extends.bind (Extends.same _) ?_
    rintro ⟨layout,next⟩
    refine Extends.bind (Extends.same _) ?_
    rintro ⟨complete,next⟩
    exact more.layer _ _ _

theorem Preserves.declarations {f g : Apply} (more : Preserves f g)
    (h : Store) (cs : List ClassDecl) :
    Extends (declarations f h cs) (declarations g h cs) := by
  induction cs generalizing h with
  | nil => exact Extends.same _
  | cons c cs ih =>
    rw [Classes.declarations,Classes.declarations]
    exact Extends.after (more.declare h c) (fun _ next => ih next)

theorem Preserves.invoke {f g : Apply} (more : Preserves f g)
    (h : Store) (i : Invocation) : Extends (invoke f h i) (invoke g h i) := by
  unfold Classes.invoke
  refine Extends.bind (Extends.same _) ?_
  intro source
  refine Extends.bind (Extends.same _) ?_
  intro id
  cases i.receiver
  all_goals
    refine Extends.bind (Extends.same _) ?_
    exact fun receiver => more id receiver i.arg h

theorem Preserves.generator {f g : Apply} (more : Preserves f g)
    (h : Store) (id : ObjectId) (a : Activation) :
    Extends (Generators.execute f h id a) (Generators.execute g h id a) := by
  unfold Generators.execute
  cases Generators.splitBody a with
  | mk body rest => exact Extends.bind (more.body _ _ body) (fun _ => Extends.same _)

theorem Preserves.resume {f g : Apply} (more : Preserves f g)
    (h : Store) (source : Iteration) :
    Extends (Generators.resume f h source) (Generators.resume g h source) := by
  unfold Generators.resume
  refine Extends.bind (Extends.same _) ?_
  rintro ⟨id,ready⟩
  simp only [Generators.next]
  cases Generators.status ready id with
  | none => exact Extends.same _
  | some state =>
    cases state with
    | completed | executing => exact Extends.same _
    | suspendedStart a | suspendedYield a => exact more.generator _ _ a

theorem Preserves.attempt {f g : Apply} (more : Preserves f g)
    (h : Store) (a : Attempt) : Extends (a.run f h) (a.run g h) := by
  cases a with
  | construct cls => exact Extends.bind (more.construction h cls) (fun _ => Extends.same _)
  | invoke i => exact Extends.bind (more.invoke h i) (fun _ => Extends.same _)
  | resume it => exact Extends.bind (more.resume h it) (fun _ => Extends.same _)

theorem Preserves.observation {f g : Apply} (more : Preserves f g)
    (h : Store) (s : Statement) : Extends (observe f h s) (observe g h s) := by
  cases s with
  | make _ cls => exact Extends.bind (more.construction h cls) (fun _ => Extends.same _)
  | next it | sameNext it _ _ => exact Extends.bind (more.resume h it) (fun _ => Extends.same _)
  | same i _ | effect i => exact Extends.bind (more.invoke h i) (fun _ => Extends.same _)
  | throws t | throwsHarness t => exact Extends.bind (more.attempt h t) (fun _ => Extends.same _)
  | own | captured | iterator => exact Extends.same _

theorem Completes.more {f g : Apply} (more : Preserves f g) {h final : Store}
    {ss : List Statement} (done : Completes f h ss final) : Completes g h ss final := by
  induction done with
  | done => exact .done
  | step hit ok _ ih => exact .step (more.observation _ _ _ hit) ok ih

theorem Program.more {p : Program} {fuel : Nat} (extra : Nat) (ok : p.success fuel) :
    p.success (fuel + extra) := by
  obtain ⟨h,final,init,stepsDone⟩ := ok
  have more := depth_add fuel extra
  exact ⟨h,final,more.declarations _ _ _ init,stepsDone.more more⟩

end JsProof.Test262.Classes
