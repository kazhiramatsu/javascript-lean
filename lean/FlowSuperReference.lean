import FlowConstructionTarget

/-! A method closes over its home, whereas its caller supplies the
receiver. Each computed key may update the home prototype or throw.
These rules also cover an arrow called after the method returns. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Super
open Construction (slot slot_params slot_cons share_slot)
open Objects (Object)
open Objects.Prototypes (encode)
open Env (find)

def hasHome (fs : List Frame) (home : Nat) : Prop :=
  slot "super." fs = some (.object home)

theorem method_home {ps : List String} (clean : "super." ∉ ps)
    (s : World) (body name home args h recv) :
    let fn := Closure.bind s none ps body name (.method home)
    hasHome (fn.start args h recv).frames home ∧ (fn.start args h recv).receiver = recv :=
  ⟨(slot_params clean args _).trans rfl,rfl⟩

theorem method_target {ps : List String} (clean : "new.target" ∉ ps)
    (s : World) (body name home args h recv) :
    Construction.target ((Closure.bind s none ps body name (.method home)).start args h recv).frames =
      some .undef :=
  (slot_params clean args _).trans rfl

theorem arrow_home {ps : List String} (clean : "super." ∉ ps)
    {s : World} {home : Nat} (bound : hasHome s.frames home) (body name args h recv) :
    let fn := Closure.save s ps body name
    hasHome (fn.start args h recv).frames home ∧
      (fn.start args h recv).receiver = s.receiver :=
  ⟨(slot_params clean args _).trans ((share_slot _ _).trans bound),rfl⟩

theorem ordinary_masks {ps : List String} (clean : "super." ∉ ps)
    (s : World) (body name args h recv) {inner : Option String}
    (separate : inner ≠ some "super.") :
    slot "super." ((Closure.bind s inner ps body name .ordinary).start args h recv).frames =
      some .undef := by
  refine (slot_params clean args _).trans ?_
  cases inner with
  | none => rfl
  | some x =>
    have diff : (x == "super.") = false := decide_eq_false (fun eq => separate (by rw [eq]))
    change slot "super." ((⟨x,_,_⟩ :: []) :: _) = _
    rw [slot_cons]
    dsimp only
    rw [diff]
    rfl

variable {sys : Machine} {m : Module} {s t u : World} {home : Nat} {e : Expr}
  {self : Val} {result : Exit Operand} {raw : Val} {err : Abrupt} {o : Object}

theorem home_iff {fs : List Frame} :
    hasHome fs home ↔ ∃ x, find "super." fs = some ⟨x,.direct (.object home),false⟩ := by
  unfold hasHome slot
  constructor
  · intro eq
    cases read : find "super." fs with
    | none => rw [read] at eq; cases eq
    | some c =>
      obtain ⟨x,p,w⟩ := c
      rw [read] at eq
      cases p <;> cases w <;> cases eq
      exact ⟨x,rfl⟩
  · rintro ⟨x,eq⟩
    rw [eq]
    rfl

def resolve (self : Val) (home : Nat) (raw : Val) (u : World) (result : Exit Operand)
    (t : World) : Prop :=
  ∃ obj, u.heap.node home = some obj ∧
    .ok (.ref (.inherited (encode obj.prototype) raw self)) = result ∧ u = t

theorem reference_iff (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self)) :
    Runs sys (evaluate m (.superGet e)) s result t ↔
      Follows sys s (eval m e) (resolve self home) result t := by
  obtain ⟨x,found⟩ := home_iff.mp bound
  rw [evaluate,superRef,Runs.read_iff,ready,found]
  apply Runs.then_iff
  intro raw u ref last
  rw [Runs.read_iff,resolve]
  cases node : u.heap.node home with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some obj =>
    constructor
    · intro ran; exact ⟨_,rfl,Runs.done_iff.mp ran⟩
    · rintro ⟨_,eq,ran⟩; cases eq; exact Runs.done_iff.mpr ran

theorem reference (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self))
    (key : Runs sys (eval m e) s (.ok raw) t) (node : t.heap.node home = some o) :
    Runs sys (evaluate m (.superGet e)) s
      (.ok (.ref (.inherited (encode o.prototype) raw self))) t :=
  (reference_iff bound ready).mpr (.inr ⟨raw,t,key,o,node,rfl,rfl⟩)

theorem key_error (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self))
    (key : Runs sys (eval m e) s (.error err) t) :
    Runs sys (evaluate m (.superGet e)) s (.error err) t :=
  (reference_iff bound ready).mpr (.inl ⟨_,key,rfl⟩)

theorem deletion (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self))
    (key : Runs sys (eval m e) s (.ok raw) t) (node : t.heap.node home = some o) :
    Runs sys (eval m (.delete (.superGet e))) s (.error .referenceError) t := by
  exact Runs.evalOperand (k := Operand.delete m) (by rw [evaluate]; rfl)
    (reference bound ready key node) .done

/-- GetThisBinding precedes evaluation of a computed name. -/
theorem uninitialized (early : Env.current s = some (.error .referenceError)) :
    Runs sys (evaluate m (.superGet e)) s (.error .referenceError) s := by
  rw [evaluate,superRef,Runs.read_iff,early]
  exact .done

theorem delete_uninitialized (early : Env.current s = some (.error .referenceError)) :
    Runs sys (eval m (.delete (.superGet e))) s (.error .referenceError) s := by
  rw [eval,evaluate,force]
  exact (uninitialized early).aborted.aborted

end JsProof.Flow.Super
