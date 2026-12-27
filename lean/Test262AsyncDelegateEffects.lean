import Test262AsyncDelegateProcess

/-!
Journal extension is independent of the promise queue. At each boundary
all ordinary object descriptors, prototypes and private external slots
are retained. The counter changes exactly once per counted hook that
was called, including on paths that subsequently reject.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate

def increment (q : Setup) : Effect → Nat
  | .read .. => 0
  | .call site _ _ =>
    match q.member site with
    | .getter (.count _) | .method (.count _) => 1
    | _ => 0

def updates (q : Setup) : List Effect → Nat
  | [] => 0
  | x::xs => increment q x + updates q xs

theorem updates_append (q : Setup) (xs ys : List Effect) :
    updates q (xs ++ ys) = updates q xs + updates q ys := by
  induction xs with
  | nil => rw [List.nil_append,updates,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,updates,updates,ih,Nat.add_assoc]

structure Changes (q : Setup) (h t : Store) : Prop where
  data : t.nodes = h.nodes
  logged : ∃ events, t.extra.effects = h.extra.effects ++ events ∧
    t.extra.calls = h.extra.calls + updates q events

variable {q : Setup} {h t u : Store}

theorem Changes.refl (q : Setup) (h : Store) : Changes q h h :=
  ⟨rfl,[],(List.append_nil _).symm,rfl⟩

theorem Changes.trans (first : Changes q h t) (second : Changes q t u) : Changes q h u := by
  obtain ⟨xs,traceX,countX⟩ := first.logged
  obtain ⟨ys,traceY,countY⟩ := second.logged
  refine ⟨second.data.trans first.data,xs ++ ys,?_,?_⟩
  · rw [traceY,traceX,List.append_assoc]
  · rw [countY,countX,updates_append,Nat.add_assoc]

theorem Changes.whole (q : Setup) (t : Store) (h : Changes q (initial q) t) :
    t.nodes = (initial q).nodes ∧ t.extra.calls = updates q t.extra.effects := by
  obtain ⟨events,trace,count⟩ := h.logged
  change t.extra.effects = events at trace
  change t.extra.calls = 0 + updates q events at count
  exact ⟨h.data,by rw [trace,count,Nat.zero_add]⟩

def Traced {α : Type} (q : Setup) (h : Store) : Option (α × Store) → Prop
  | none => True
  | some pair => Changes q h pair.2

theorem Changes.before {α : Type} {result : Option (α × Store)}
    (first : Changes q h t) (next : Traced q t result) : Traced q h result := by
  rcases result with (_|⟨_,_⟩)
  · exact True.intro
  · exact first.trans next

theorem Traced.after {α : Type} {result : Option (α × Store)} {a : α}
    (traced : Traced q h result) (ran : result = some (a,t)) : Changes q h t := by
  rw [ran] at traced
  exact traced

theorem invoke_changes {b : Body} {site : Site}
    (active : q.member site = .getter b ∨ q.member site = .method b)
    (self : Objects.Value) (args : List Objects.Value) (h : Store) :
    Changes q h (invoke site (note h (.call site self args)) b).2 := by
  rcases active with (e|e) <;> cases b <;>
    refine ⟨rfl,[.call site self args],rfl,?_⟩ <;>
    rw [updates,increment,e] <;> rfl

theorem call_changes (q : Setup) (h : Store) (fn : Nat)
    (self : Objects.Value) (args : List Objects.Value) :
    Changes q h (call q fn self args h).2 := by
  unfold call
  cases siteAt fn with
  | none => exact Changes.refl _ _
  | some s =>
    dsimp only
    cases e : q.member s with
    | getter b => exact invoke_changes (.inl e) _ _ _
    | method b => exact invoke_changes (.inr e) _ _ _
    | _ => exact Changes.refl _ _

theorem descriptor_changes (q : Setup) (h : Store) (self : Objects.Value)
    (d : Option Objects.Descriptor) :
    Changes q h (Objects.readDescriptor (call q) h self d).2 := by
  cases d with
  | none => exact Changes.refl _ _
  | some d =>
    cases d with
    | data => exact Changes.refl _ _
    | accessor get _ _ _ =>
      cases get with
      | none => exact Changes.refl _ _
      | some g => exact call_changes q h g self []

theorem read_changes (q : Setup) (h : Store) (s : Site) :
    Traced q h (read q h s) := by
  let u := note h (.read s s.owner)
  have logged : Changes q h u := ⟨rfl,[.read s s.owner],rfl,rfl⟩
  unfold read Objects.get
  change Traced q h ((Objects.search u s.owner s.key 1).map _)
  cases (Objects.search u s.owner s.key 1) with
  | none => exact True.intro
  | some d => exact logged.trans (descriptor_changes q u _ (d.map Objects.Found.descriptor))

theorem reply_changes (q : Setup) (h : Store) (id : Nat)
    (args : List Objects.Value) (r : Reply) : Changes q h (callReply q id args h r).2 := by
  cases r with
  | normal v =>
    cases v with
    | object fn => exact call_changes q h fn (.object id) args
    | _ => exact Changes.refl _ _
  | _ => exact Changes.refl _ _

theorem next_changes (q : Setup) (h : Store) : Traced q h (takeNext q h) := by
  rw [takeNext]
  cases readStep : read q h .next with
  | none => exact True.intro
  | some out =>
    rcases out with ⟨v,t⟩
    exact ((read_changes _ _ _).after readStep).trans (reply_changes q t 1 [.undef] v)

theorem result_changes (q : Setup) (h : Store) (async : Bool) (r : Reply) :
    Traced q h (iteratorResult q async h r) := by
  cases r with
  | normal v =>
    cases v with
    | object n =>
      match n with
      | 0 | _+2 => exact True.intro
      | 1 => cases async <;> first | exact True.intro | exact next_changes q h
    | _ => exact Changes.refl _ _
  | _ => exact Changes.refl _ _

theorem method_changes (q : Setup) (h : Store) (async : Bool) (m : Reply) :
    Traced q h (fromMethod q async h m) := by
  unfold fromMethod
  have ran := reply_changes q h 0 [] m
  cases e : callReply q 0 [] h m with
  | mk v t =>
    rw [e] at ran
    exact Changes.before ran (result_changes q t async v)

theorem fallback_changes (q : Setup) (h : Store) : Traced q h (fallback q h) := by
  rw [fallback]
  cases e : read q h .synchronous with
  | none => exact True.intro
  | some out =>
    rcases out with ⟨v,t⟩
    exact ((read_changes _ _ _).after e).before (method_changes q t false v)

theorem acquire_changes (q : Setup) (h : Store) : Traced q h (acquire q h) := by
  cases e : read q h .asynchronous with
  | none => rw [acquire,e]; exact True.intro
  | some out =>
    rcases out with ⟨v,t⟩
    have got := (read_changes _ _ _).after e
    cases present : missing v with
    | false => rw [uses_async e present]; exact got.before (method_changes _ _ _ _)
    | true => rw [uses_sync e present]; exact got.before (fallback_changes _ _)

end JsProof.Test262.AsyncDelegate
