import FlowForOfProfile
import Test262ForOfArgumentsBody

/-!
Assignment updates the formal and propagates the write to its index
only when linked. The assignments a=b, b=c and c=i use three successive
stores. The unrelated mutation form doubles the following slot after
the read and preserves the arguments object's length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Arguments (Atom Binding Triple Frame Call Visit lookup write num twice doubleAt)
open Objects.Assign (indexKey)
abbrev Program := ForOf.Arguments.Program
variable {p : Program} {c : Call} {s t : Frame} {v : Visit} {xs : List Visit} {n i : Nat}

def assign (slot : Nat) (b : Binding) (formals : Triple) : Code Frame Unit :=
  .read fun f => .write {f with params := some formals} <|
    if b.linked then
      .read fun g => .write {g with args := write g.args slot b.value} (.done ())
    else .done ()

theorem assign_eq (i : Nat) (b : Binding) (formals : Triple) (s : Frame) :
    store (assign i b formals) s =
      some ⟨ForOf.Arguments.putLinked s.args i b,some formals⟩ := by
  rw [assign,store_read,store_write,ForOf.Arguments.putLinked]
  cases b.linked <;> rfl

def move (i : Nat) (p : Triple) : Code Frame Unit :=
  let a := {p.a with value := p.b.value}
  let b := {p.b with value := p.c.value}
  let c := {p.c with value := num i}
  (assign 0 a {p with a := a}).bind fun _ =>
    (assign 1 b ⟨a,b,p.c⟩).bind fun _ => assign 2 c ⟨a,b,c⟩

theorem move_eq (i : Nat) (p : Triple) (s : Frame) :
    store (move i p) s = some (ForOf.Arguments.rotate s.args p i) := by
  rw [move]
  dsimp only
  rw [store_then,assign_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [store_then,assign_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [assign_eq];rfl

def before (c : Call) (i : Nat) : Code Frame Unit :=
  .read fun f => match c,f.params with
    | .aliasing ..,some params => move i params
    | .inspect _,none | .mutate ..,none => .done ()
    | _,_ => .blocked "parameters differ from the call"

theorem before_eq (c : Call) (i : Nat) (s : Frame) :
    store (before c i) s = ForOf.Arguments.before c s i := by
  rw [before,store_read]
  unfold ForOf.Arguments.before
  cases c <;> cases s.params <;> first | rfl | exact move_eq ..

def double (i : Nat) : Code Frame Unit :=
  .read fun f =>
    if i < Objects.Arrays.maxLength then
      fetch (twice (f.args.own (indexKey i))) fun v =>
        .write {f with args := write f.args i v} (.done ())
    else .blocked "invalid index"

def after (c : Call) (i : Nat) : Code Frame Unit :=
  match c with
  | .mutate .. => double i
  | _ => .done ()

theorem after_eq (c : Call) (i : Nat) (s : Frame) :
    store (after c i) s = ForOf.Arguments.after c s i := by
  cases c with
  | inspect | aliasing => rfl
  | mutate =>
    rw [after,double,store_read,ForOf.Arguments.after]
    by_cases small : i < Objects.Arrays.maxLength
    · rw [ite_eq_left small,ite_eq_left small,doubleAt]
      cases twice (s.args.own (indexKey i)) <;> rfl
    · rw [ite_eq_right small,ite_eq_right small];rfl

end JsProof.Test262.ForOfArgumentsComposition
