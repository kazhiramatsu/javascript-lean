import FlowHeritageAgreement
import ObjectDefaultDerived

/-! The implicit constructor forwards the given list. Its computation
has neither a user-supplied argument expression nor a lexical binding
stage. The same parent check and field stages serve both operations. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Heritage.Sampling
variable {m : Module} {s t : World} {id nt : Nat} {o : Objects.Object}
  {out : Reply} {args : List Val}

def methods (m : Module) (id nt : Nat) (o : Objects.Object) (s : World) (n : Nat) :
    DefaultDerived.Methods World (Option Abrupt) (Option Nat) (List Val) Val where
  parent w := (.ok o.prototype,w)
  constructor base := !(rejected m s nt base)
  typeError := some .typeError
  construct w base vs target := sample m (construct m (target.getD 0) vs base) n w
  elements := elements m id n

def implicitCall (m : Module) (id nt : Nat) (o : Objects.Object) (args : List Val)
    (s : World) (n : Nat) : Receipt :=
  DefaultDerived.run (methods m id nt o s n) args (some nt) s

def targetFields (id : Nat) : Val → Action Val
  | .object target => initFields id target false
  | _ => .blocked "non-object construction result"

theorem target_models (m : Module) (id : Nat) (v : Val) :
    Models m (targetFields id v) (init m id v) := by
  cases v with
  | object i => exact init_models m id i
  | _ =>
    constructor
    · intro s n x t eq
      cases x <;> cases eq
    · intro s x t ran
      cases ran

theorem implicit_stages (m : Module) (id nt : Nat) (o : Objects.Object) (args : List Val)
    (s : World) (n : Nat) :
    observe (implicitCall m id nt o args s n) =
      seq (build m nt args o.prototype) (init m id) n s := by
  rw [implicitCall,DefaultDerived.run,SuperCall.run,seq,build]
  dsimp only [DefaultDerived.Methods.ops,methods,Option.getD]
  cases rejected m s nt o.prototype with
  | true => rfl
  | false =>
    rw [ite_eq_right (show ¬false = true by decide)]
    cases sample m (construct m nt args o.prototype) n s with
    | mk r u =>
      cases r with
      | error e => rfl
      | ok v =>
        dsimp only
        rw [init]
        cases elements m id n u v with
        | mk z w => cases z <;> rfl

theorem implicit_models (m : Module) (id nt : Nat) (o : Objects.Object) (args : List Val) :
    Models m (Act.bind (construct m nt args o.prototype) (targetFields id))
      (fun n s => observe (implicitCall m id nt o args s n)) :=
  ((build_models m nt args o.prototype).bind (target_models m id)).same
    (fun n s => implicit_stages m id nt o args s n)

theorem forward_iff (node : s.heap.node id = some o) :
    Runs (system m) (forward m id nt args) s out t ↔
      ∃ n, observe (implicitCall m id nt o args s n) = (tag out,t) := by
  rw [forward,Runs.read_iff,node]
  exact (implicit_models m id nt o args).iff

theorem automatic_iff {fn : Closure} {data : ClassData}
    (dynamic : Module.nativeAt m id = none)
    (node : s.heap.node id = some o) (found : closureAt s.heap id = some fn)
    (cls : fn.classData = some data) (child : data.derived = true)
    (auto : data.automatic = true) :
    Runs (system m) (.send (.derived id nt args)) s out t ↔
      ∃ n, observe (implicitCall m id nt o args s n) = (tag out,t) := by
  rw [← forward_iff node,Runs.send_iff,
    and_iff_right (show (system m).permit (.derived id nt args) s from trivial)]
  change Runs _ (derived m id nt args) _ _ _ ↔ _
  rw [derived,dynamic]
  change Runs _ (derivedClosure m id nt args) _ _ _ ↔ _
  rw [derivedClosure,Runs.read_iff,found]
  dsimp only
  rw [cls]
  dsimp only
  rw [child,auto]
  rfl

end JsProof.Flow.Heritage.Sampling
