import FlowAnnexBindingLocal
import Test262AnnexBindingCases

/-!
Read the outer lexical binding before block selection and after
popping the shadowing frame. The script-level lexical collision forbids
an alias. Projection back to the caller state keeps the allocation
and returns exactly the two reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBindingComposition
open Objects Flow.Linear AnnexBinding
open AnnexEval (State Home V Form Block Literal)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {form : Form} {s t : State} {x y : V} {strict : Bool} {n : Nat}


open AnnexEvalComposition (aliases aliases_eq choose choose_eq)
open AnnexConflictComposition (fields push push_eq)
open AnnexConflict (Inner start after leave shadow)

def top : Code Inner V := .read fun m => fetch m.env.head? .done

def inside (form : Form) : Code Inner (V × V) :=
  top.bind fun x =>
    (fields.lift id (choose form.control)).bind fun
      | .alternate => .blocked "unexpected branch"
      | .f => (push .undef).bind fun _ =>
        (modify leave).bind fun _ =>
          top.bind fun y => (modify leave).bind fun _ => .done (x,y)

theorem inside_eq (form : Form) (s : State) (v : V) (tail : List V) :
    effect (inside form) ⟨v::tail,s⟩ = some ((v,v),⟨tail,after s⟩) := by
  let m : Inner := ⟨v::tail,s⟩
  have read : Trace top m v m := trace_iff.mpr rfl
  have selected : Trace (fields.lift id (choose form.control)) m .f m := by
    rw [Trace,trace_iff,lift_eq,choose_eq,← AnnexEval.Form.selected,AnnexEval.selects];rfl
  apply trace_iff.mp
  refine bind_iff.mpr ⟨_,_,read,bind_iff.mpr ⟨_,_,selected,?_⟩⟩
  refine then_iff.mpr ⟨_,trace_iff.mpr (push_eq m .undef),?_⟩
  let back := leave (shadow .undef m)
  refine then_iff.mpr ⟨back,trace_iff.mpr rfl,?_⟩
  have again : Trace top back v back := trace_iff.mpr rfl
  exact bind_iff.mpr ⟨_,_,again,then_iff.mpr ⟨_,trace_iff.mpr rfl,.refl⟩⟩

def withLet (home : Home) (n : Nat) (form : Form) : Code State Seen :=
  (aliases .absent home true
    (AnnexConflict.aliases [⟨.scriptLet,.f⟩] form.declarations)).bind fun _ =>
      .read fun s =>
        (isolate (Inner.mk [num n] s) (inside form)).bind fun out =>
          .write out.2.state <|
            match home with
            | .caller => two "after" out.1.1 out.1.2 false
            | .global => .done ({},[out.1.1,out.1.2])

theorem lexical_runs (home : Home) (n : Nat) (form : Form) :
    Produces (withLet home n form) {} (letResult home n form) := by
  rw [Produces,Trace,trace_iff,withLet,resume,aliases_eq,lexical]
  dsimp only [Bind.bind,Option.bind]
  rw [effect,sequence,isolate_eq,inside_eq form _ _ []]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [effect]
  cases home with
  | global => rfl
  | caller => exact trace_iff.mp (readback.mpr (direct_pair ..).1)

end JsProof.Test262.AnnexBindingComposition
