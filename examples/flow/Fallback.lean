import FlowInput

namespace UserProof
open JsProof.Flow
set_option backward.match.sparseCases false
set_option maxHeartbeats 2500000

abbrev m := FlowInput.program
def choose (args : List Val) (other : Val) : Val :=
  let x := args.headD .undef
  if nullish x then other else x

def spec (name : String) (other : List Val → Val) : Contract where
  name := name
  pre := fun _ _ _ => True
  post := fun h _ args out t => t = h ∧ out = .ok (choose args (other args))

def contracts := [spec "limit" (fun _ => num (2^53-1)),
  spec "fallback" (fun _ => number .posInfinity),
  spec "substitute" (fun args => args.tail.headD .undef)]

def entry (name : String) (extra : List String) (alternative : Expr) : Decl :=
  ⟨name,"x" :: extra,true,[.ret (.binary .coalesce (.ident "x") alternative)]⟩

abbrev sys := guarded m contracts
def start (h : Heap) (r : Val) (args : List Val) (extra : List String) : World :=
  ⟨h,[Env.params ("x" :: extra) args],r⟩

theorem all (name : String) (extra : List String) (alternative : Expr) (other : List Val → Val)
    (read : ∀ h r args, let s := start h r args extra
      Runs sys (eval m alternative) s (.ok (other args)) s) :
    Satisfies m contracts (entry name extra alternative) (spec name other) := by
  refine ⟨rfl,Contract.witness (args := []) (by intro _ bad; cases bad) trivial,?_⟩
  intro h r args _
  let s := start h r args extra
  have found : Module.lookup m s "x" = some (args.headD .undef) := by
    cases args <;> rfl
  exact ⟨_,s,Runs.returned ((Runs.localValue found).coalesce (fun _ => read h r args)),rfl,rfl⟩

theorem checked : Verified m contracts := by
  refine ⟨(by intro bad; cases bad),(by decide +kernel),.cons
    (all "limit" [] (.fixed (.numeric (.checked .maxSafe))) _ ?_)
    (.cons (all "fallback" [] (.ident "Infinity") _ ?_)
      (.cons (all "substitute" ["undefined"] (.ident "undefined") _ ?_) .nil))⟩
  · intro h r args
    exact Runs.fixed_value (p := .numeric (.checked .maxSafe)) (by cases args <;> rfl)
  · intro h r args
    exact Runs.global_value (by cases args <;> rfl) rfl rfl rfl
  · intro h r args
    apply Runs.localValue
    cases args with
    | nil => rfl
    | cons _ tail => cases tail <;> rfl

end UserProof
