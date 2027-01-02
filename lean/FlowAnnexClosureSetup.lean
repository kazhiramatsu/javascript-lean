import FlowAnnexEvalBindings
import FlowLinearIsolate
import Test262AnnexClosureCapture

/-!
Instantiate the alias, allocate the function and publish its identity.
Only a wrapper needs an additional global varBinding slot. Resolve the
original callee after the snapshot assignment, still in the live frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexClosureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexClosure (Closure)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {p : Closure} {r z : State} {f v : V} {strict : Bool} {alias : Object}


open AnnexEvalComposition (declare aliases aliases_eq executeBlock executeBlock_eq
  get get_eq overwrite overwrite_eq)
open AnnexClosure (globalAlias preserved)

def create (p : Closure) : Code State Unit :=
  (aliases .absent p.home true p.code.form.declarations).bind fun _ =>
    executeBlock p.home ⟨p.code.form,.text p.code.returned⟩

theorem create_iff : Trace (create p) {} () r ↔ AnnexClosure.create p = some r := by
  rw [Trace,store_trace,create,store_then,aliases_eq,AnnexClosure.create]
  exact Eq.to_iff (congrArg (fun out => out = some r)
    (continue_eq (executeBlock_eq _ _)))

def reserve : Home → Code Object Unit
  | .global => .done ()
  | .caller => declare (key "varBinding") false

theorem reserve_eq (p : Closure) : store (reserve p.home) {} = some (globalAlias p) := by
  unfold globalAlias
  cases p.home <;> rfl

def capture (p : Closure) (obj : Object) : Code State Object :=
  match p.home with
  | .global => .done obj
  | .caller =>
    (get .caller .f).bind fun found =>
      (isolate obj (overwrite "varBinding" found)).bind fun out => .done out.2

theorem capture_eq (p : Closure) (s : State) :
    effect (capture p (globalAlias p)) s = (AnnexClosure.capture p s).map fun a => (a,s) := by
  unfold capture AnnexClosure.capture globalAlias
  cases p.home with
  | global => rfl
  | caller =>
    dsimp only
    rw [sequence,get_eq]
    cases AnnexEval.get s .caller .f with
    | none => rfl
    | some value =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [sequence,isolate_eq,store_effect,overwrite_eq]
      rfl

def setup (p : Closure) : Code State (Object × V) :=
  (isolate ({} : Object) (reserve p.home)).bind fun slots =>
    (create p).bind fun _ =>
      (capture p slots.2).bind fun alias =>
        (get p.home .f).bind fun original => .done (alias,original)

theorem setup_eq (p : Closure) :
    effect (setup p) {} = some ((preserved p,p.self),p.realm) := by
  rw [setup,sequence,isolate_eq,store_effect,reserve_eq]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,trace_iff.mp (create_iff.mpr (AnnexClosure.created p))]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,capture_eq,AnnexClosure.captured]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,get_eq,AnnexClosure.published_self]
  rfl

theorem setup_iff : Trace (setup p) {} (alias,f) r ↔
    AnnexClosure.create p = some r ∧ AnnexClosure.capture p r = some alias ∧
      AnnexEval.get r p.home .f = some f := by
  rw [Trace,trace_iff,setup_eq,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq,
    AnnexClosure.created,Option.some.injEq]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,AnnexClosure.captured p,AnnexClosure.published_self p⟩
  · rintro ⟨rfl,a,b⟩
    exact ⟨⟨Option.some.inj ((AnnexClosure.captured p).symm.trans a),
      Option.some.inj ((AnnexClosure.published_self p).symm.trans b)⟩,rfl⟩

end JsProof.Test262.AnnexClosureComposition
