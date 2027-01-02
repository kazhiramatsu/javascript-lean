import FlowAnnexBarrierBlock
import Test262AnnexLocalArguments

/-!
The callable allocates a fresh object and retains its return code.
The lexical store has separate transitions for reservation, first
initialization and assignment. Creating arguments after the parameter
check follows JsInterpreter.v 1283–1338 and JsPrettyRules.v 3057–3073.
Annex B can copy to this existing mutable cell even when a fresh
arguments binding would be disallowed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


open AnnexEvalComposition (functions)

theorem next {A B S : Type} {s t : S} {x : A} {op : Code S A}
    (h : effect op s = some (x,t)) (k : A → Code S B) :
    effect (op.bind k) s = effect (k x) t := by
  rw [sequence,h];rfl

theorem proceed {A S : Type} {s t : S} {op : Code S Unit}
    (h : store op s = some t) (k : Code S A) : effect (op.bind fun _ => k) s = effect k t :=
  next (by rw [store_effect,h];rfl) _

def named (name : String) : Code State Nat :=
  (functions.lift id (GeneratorMetaComposition.ordinary name)).bind fun i =>
    .read fun s => .write {s with returns := (i,.undef)::s.returns} (.done i)

theorem named_eq (name : String) (s : State) :
    effect (named name) s = some (AnnexLocal.named s name) := by
  rw [named,sequence,lift_eq,GeneratorMetaComposition.ordinary_eq]
  rfl

def create (i : Nat) (v : V) : Code Store Unit :=
  (modify (reserve i false)).bind fun _ => update (LexicalInit.install i v)

def initialCell (i : Nat) (v : V) (s : Store) := initialized i false v (reserve i false s)

theorem create_eq (i : Nat) (v : V) (s : Store) :
    store (create i v) s = some (initialCell i v s) := by
  rw [create,store_prefix (modify_eq ..),update_eq]
  exact (LexicalInit.once i false v v s).1

def load (i : Nat) : Code Store V :=
  .read fun s => match LexicalInit.lookup i s with
  | some ⟨_,.initialized v⟩ => .done v
  | _ => .blocked "no initialized binding"

theorem load_eq (i : Nat) (s : Store) :
    effect (load i) s = (AnnexLocal.cell i s).map fun v => (v,s) := by
  rw [load,effect,AnnexLocal.cell]
  cases LexicalInit.lookup i s with
  | none => rfl
  | some b => cases b with | mk _ slot => cases slot <;> rfl

def replace (i : Nat) (v : V) : Code Store Unit :=
  .read fun s => match LexicalInit.lookup i s with
  | some ⟨false,.initialized _⟩ => .write (initialized i false v s) (.done ())
  | _ => .blocked "missing or fixed binding"

theorem replace_eq (i : Nat) (v : V) (s : Store) :
    store (replace i v) s = AnnexLocal.assign i v s := by
  rw [replace,store_read,AnnexLocal.assign]
  cases LexicalInit.lookup i s with
  | none => rfl
  | some b => cases b with | mk fixed slot => cases fixed <;> cases slot <;> rfl

theorem replaced (i : Nat) (v w : V) (s : Store) :
    Trace ((create i v).bind fun _ => (replace i w).bind fun _ => load i)
      s w (initialized i false w (initialCell i v s)) := by
  rw [Trace,trace_iff,proceed (create_eq ..),proceed
    (show store (replace i w) (initialCell i v s) = some (initialized i false w (initialCell i v s)) from
      (replace_eq ..).trans (AnnexLocal.assigned i v w (reserve i false s)).1),load_eq,
    (AnnexLocal.assigned i v w (initialCell i v s)).2]
  rfl

end JsProof.Test262.AnnexLocalComposition
