import FlowClassicForBudget
import Test262ClassicForLabelNested

/-!
A counted loop accepts a compound body including a nested loop.
Only a matching continue triggers the counter update. A labeled break
is discharged after the current loop has returned its exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForLabelComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models within within_iff execution_iff Execution)
open ClassicForLabel (Counter Transfer Target State jump discharge takeSingle takePair digit inner)
open ForOf (Exit)
variable {S : Type} {how : Transfer} {target : Target} {cut limit : Nat}
  {s t : ClassicForLabel.State}


def counter (c : Counter S) (body : Code S Exit) : Actions S where
  init := .read fun s => .write (c.init s) (.done (.ok ()))
  copy := .done (.ok ())
  test := .read fun s => .done (.ok (.primitive (.flag (decide (0 < c.left s)))))
  body := body
  increment := .read fun s => .write (c.bump s) (.done (.ok ()))

theorem counter_models {c : Counter S} {body : Code S Exit}
    (ok : ∀ s, effect body s = some (c.body s)) :
    Models (counter c body) c.machine :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,ok,fun _ => rfl⟩

def deliver (a : Actions S) (labels : List String) (budget : Nat) (label : String) : Code S Exit :=
  (within a labels budget).bind fun endLoop => .done (discharge (some label) endLoop.2)

theorem deliver_eq {a : Actions S} {m : ClassicFor.Loop S} {labels : List String}
    {n budget : Nat} {s : S} {r : ClassicFor.Final S} (law : Models a m)
    (enough : n ≤ budget) (completed : ClassicFor.Execution m labels n s r) (label : String) :
    effect (deliver a labels budget label) s = some (discharge (some label) r.exit,r.state) := by
  have run := within_iff.mpr ⟨n,enough,(execution_iff law).mpr completed⟩
  rw [deliver,sequence,trace_iff.mp run]
  rfl

def append (digits : Values.Text) : Code ClassicForLabel.State Exit :=
  .read fun s =>
    let text := s.text ++ digits
    .write {s with text := text} (.read fun u =>
      .write {u with writes := u.writes ++ [u.text]} (.done (.normal (some (.text u.text)))))

def pair (how : Transfer) (cut : Nat) (target : Target) : Code ClassicForLabel.State Exit :=
  .read fun s => if takePair how cut s.i s.j then .done (jump how target)
    else append (ClassicForLabel.digit s.i ++ ClassicForLabel.digit s.j)

def nested (how : Transfer) (cut : Nat) (target : Target) :=
  counter (inner how cut target) (pair how cut target)

theorem nested_models (how cut target) :
    Models (nested how cut target) (inner how cut target).machine := by
  apply counter_models
  intro s
  change effect (pair how cut target) s = some (ClassicForLabel.pairStep how cut target s)
  rw [pair,effect,ClassicForLabel.pairStep]
  cases takePair how cut s.i s.j <;> rfl

def row (how : Transfer) (cut : Nat) (target : Target) : Code ClassicForLabel.State Exit :=
  .read fun s => deliver (nested how cut target) ["nested"] (s.i+2) "nested"

theorem row_eq (how cut target s) :
    effect (row how cut target) s = some (ClassicForLabel.row how cut target s) := by
  obtain ⟨_,_,enough,ran,eq,_⟩ := ClassicForLabel.row_execution how cut target s
  rw [row,effect,eq]
  exact deliver_eq (nested_models ..) enough ran _

theorem preserved {e : Exit} (ran : Trace (row how cut target) s e t) :
    t.i = s.i := by
  rw [Trace,trace_iff,row_eq] at ran
  obtain ⟨_,_,_,_,eq,kept⟩ := ClassicForLabel.row_execution how cut target s
  rw [eq] at ran
  cases ran
  exact kept

end JsProof.Test262.ClassicForLabelComposition
