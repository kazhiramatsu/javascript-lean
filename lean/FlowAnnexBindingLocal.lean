import FlowAnnexBindingCapture

/-!
A formal parameter supplies the initial cell at direct eval entry.
The fresh-local case instead allocates undefined, overwrites it and
captures that write before executing the lexical declaration.
Each proof constructs the trace from the initial empty state.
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


open AnnexEvalComposition (aliases aliases_eq get get_eq write write_iff
  executeBlock executeBlock_eq)

def Produces (plan : Code State Seen) (s : State) (out : Output) :=
  Trace plan s (out.captured,out.values) out.scope

theorem unique {plan : Code State Seen} {a b : Output}
    (left : Produces plan s a) (right : Produces plan s b) : a = b := by
  obtain ⟨eq,h⟩ := AnnexEvalComposition.unique left right
  cases a
  cases b
  cases eq
  cases h
  rfl

theorem read_f (ok : AnnexEval.get s home .f = some x) :
    Trace (get home .f) s x s := by
  rw [Trace,trace_iff,get_eq,ok]
  rfl

theorem install {b : Literal} (ok : AnnexEval.Installed home b s t) (form : Form) :
    Trace (executeBlock home ⟨form,b⟩) s () t := by
  rw [Trace,store_trace,executeBlock_eq,AnnexEval.executeBlock_iff]
  exact ⟨AnnexEval.selects _,ok⟩

def bindParam (v : V) : Code State Unit :=
  .read fun s => .write {s with locals := s.locals.set .f v} (.done ())

def existing (n : Nat) (form : Form) : Code State Seen :=
  (bindParam (num n)).bind fun _ =>
    (aliases .absent .caller true form.declarations).bind fun _ =>
      (get .caller .f).bind fun x =>
        (executeBlock .caller ⟨form,.undef⟩).bind fun _ =>
          (get .caller .f).bind fun y => two "after" x y true

theorem retained (n : Nat) (form : Form) :
    Trace (aliases .absent .caller true form.declarations)
      (parameter (num n)) () (localState form (num n)) := by
  rw [Trace,store_trace,aliases_eq,with_parameter]

theorem existing_runs (n : Nat) (form : Form) :
    Produces (existing n form) {} (paramResult n form) := by
  have bound : Trace (bindParam (num n)) {} () (parameter (num n)) :=
    trace_iff.mpr rfl
  have copy := into_local (num n) form .undef
  refine then_iff.mpr ⟨_,bound,then_iff.mpr ⟨_,retained n form,?_⟩⟩
  refine bind_iff.mpr ⟨num n,_,read_f rfl,then_iff.mpr ⟨_,install copy form,?_⟩⟩
  exact bind_iff.mpr ⟨_,_,read_f copy.target,readback.mpr (function_pair _ _ _ _ copy.call)⟩

def fresh (n : Nat) (form : Form) : Code State Seen :=
  (aliases .absent .caller true form.declarations).bind fun _ =>
    (get .caller .f).bind fun x =>
      (write .caller .f (num n)).bind fun _ =>
        (get .caller .f).bind fun y =>
          (executeBlock .caller ⟨form,.undef⟩).bind fun _ => two "changed" x y false

theorem fresh_runs (n : Nat) (form : Form) :
    Produces (fresh n form) {} (initResult n form) := by
  have start : Trace (aliases .absent .caller true form.declarations) {} ()
      (localState form .undef) := by
    rw [Trace,store_trace,aliases_eq,empty_caller]
  refine then_iff.mpr ⟨_,start,bind_iff.mpr ⟨.undef,_,read_f rfl,?_⟩⟩
  have copy := into_local (num n) form .undef
  refine then_iff.mpr ⟨_,write_iff.mpr (mutable form .undef (num n)),?_⟩
  refine bind_iff.mpr ⟨num n,_,read_f rfl,then_iff.mpr ⟨_,install copy form,?_⟩⟩
  exact readback.mpr (direct_pair ..).2

end JsProof.Test262.AnnexBindingComposition
