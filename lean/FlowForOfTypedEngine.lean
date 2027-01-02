import FlowForOfGenerator
import Test262ForOfTypedLoop

/-!
The next element is fetched from the live table. In a successful body
the queue is shifted, the old value recorded, the optional edit executed
and the index advanced before the next pull. On a mismatch no write
takes place and the common engine handles abrupt completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfTypedComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final)
open ForOf.Typed (Edit cell datum supported allowed)
open ForOfComposition (Actions Models)
abbrev World := ForOf.Typed.State
abbrev Program := ForOf.Typed.Program
variable {p : Program} {s t : World} {e : Option Edit} {r : Final World}

def pull : Code World Pull :=
  .read fun s => match cell s.table s.index with
    | none => .done .done
    | some x => .done (.item (.num x))

def update (e : Option Edit) : Code World Unit :=
  match e with
  | none => .done ()
  | some w => .read fun s =>
      .write {s with table := ForOf.Typed.change w.value s.table w.index} (.done ())

def advance (e : Option Edit) (x : Scalar) (n : Nat) (rest : List Nat) : Code World Exit :=
  .read fun s =>
    .write {s with expected := rest,observations := s.observations ++ [(x,n)]} <|
    (update e).bind fun _ => .read fun t =>
    .write {t with index := t.index+1} (.done (.normal (some (.num (t.index+1)))))

theorem advance_eq (e : Option Edit) (x : Scalar) (n : Nat) (rest : List Nat) (s : World) :
    effect (advance e x n rest) s = some (.normal (some (.num (s.index+1))),s.advance e x n rest) := by
  cases e <;> rfl

def body (e : Option Edit) (x : Scalar) : Code World Exit :=
  .read fun s => match s.expected with
    | [] => .done (.raised (.test none))
    | y::ys => if Harness.same x.datum (datum y) then advance e x y ys
      else .done (.raised (.test none))

def machine (e : Option Edit) : Actions World :=
  ⟨pull,body e,⟨.done .absent,.done (.thrown .typeError)⟩⟩

theorem model (e : Option Edit) : Models (machine e) (ForOf.Typed.engine e) := by
  constructor
  · intro s
    change effect pull s = some (ForOf.Typed.pull s)
    rw [pull,effect,ForOf.Typed.pull]
    cases cell s.table s.index <;> rfl
  · intro x s
    change effect (body e x) s = some (ForOf.Typed.executeBody e x s)
    rw [body,effect,ForOf.Typed.executeBody]
    cases s.expected with
    | nil => rfl
    | cons y ys =>
      dsimp only
      cases Harness.same x.datum (datum y) with
      | false => rfl
      | true => exact advance_eq e x y ys s
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem unchanged {x : Scalar} {n : Nat} {rest : List Nat}
    (queue : s.expected = n::rest) (bad : Harness.same x.datum (datum n) = false) :
    Trace (body e x) s (.raised (.test none)) s := by
  rw [Trace,trace_iff,body,effect,queue]
  dsimp only
  rw [bad];rfl

end JsProof.Test262.ForOfTypedComposition
