import Test262ForwardReceiverSyntax

/-! An ordinary fresh realm projected onto disjoint variable/property
names. Node 0 is the intrinsic root, 1 the Script global this and
2 the function whose call/apply method is used. No function internals
or wrapper prototypes can be reached by the allowed keys. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardReceiver
open Objects
open Objects.FunctionDispatch (collect)
open DescriptorScripts (Store V root normalObject bindName)
open Objects.ArrayCallback (BindsThis bindThis)
open Values (Datum)

def global : ObjectId := 1
def callee : ObjectId := 2

def realm : Store :=
  ⟨[{},normalObject,normalObject],{}⟩

def boxProto (_ : V) : Option ObjectId := some root

def remember (s : DescriptorScripts.State) (i : ObjectId) : V → DescriptorScripts.State
  | .primitive d => { s with wrappers := i :: s.wrappers, boxed := (i,d) :: s.boxed }
  | _ => s

def box : Assign.Boxing DescriptorScripts.State := Assign.freshBox boxProto remember

def make (h : Store) : Seed → Option (V × Store)
  | .literal d => some (.primitive d,h)
  | .object =>
    let (i,u) := h.allocate normalObject
    some (.object i,u)
  | .function => do
    let (.normal v,t) := DescriptorScripts.closure h .empty | none
    return (v,t)
  | .boxed d => do
    let (.normal i,t) ← box h (.primitive d) | none
    return (.object i,t)

def setup (p : Program) : Option Store := do
  let h ← match p.subject with
    | none => some realm
    | some (x,seed) => do
      let (v,t) ← make realm seed
      return bindName t x v
  match p.invoke.context with
  | .construct _ out =>
    let (i,t) := h.allocate normalObject
    return bindName t out (.object i)
  | _ => return h

def argument (h : Store) : Argument → Option V
  | .direct d => some (.primitive d)
  | .reference x => DescriptorScripts.lookup h x

def inside (strict : Bool) (b : Target) : FunctionDispatch.Invoke DescriptorScripts.State :=
  fun h _ arg _ => do
    let (.object i,t) ← bindThis box global (b.strict strict) h arg | none
    let u ← BoundInvocation.put t i (.string (Assignments.ascii b.key)) (.primitive b.value)
    return (.normal (if b.returnsThis then .object i else .undef),u)

def Returned (strict : Bool) (b : Target) (h : Store) (arg v : V) (t : Store) : Prop :=
  ∃ i s, BindsThis box global h (b.strict strict) arg (.object i) s ∧
    Objects.Set BoundInvocation.deny s i (.string (Assignments.ascii b.key))
      (.primitive b.value) (.object i) s.nodes.length (.normal true,t) ∧
    v = (if b.returnsThis then .object i else .undef)

theorem inside_iff {strict : Bool} {b : Target} {h t : Store} {arg v : V}
    {i : ObjectId} {vs : List V} :
    inside strict b h i arg vs = some (.normal v,t) ↔ Returned strict b h arg v t := by
  constructor
  · intro hit
    obtain ⟨⟨self,s⟩,bound,rest⟩ := Assign.bind_some_iff.mp hit
    cases self with
    | object j =>
      obtain ⟨u,write,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      refine ⟨j,s,ArrayCallback.bindThis_iff.mp bound,Objects.set_iff.mpr ?_,rfl⟩
      obtain ⟨⟨r,z⟩,assigned,e⟩ := Assign.bind_some_iff.mp write
      cases r with
      | normal ok => cases ok <;> cases e; exact assigned
      | _ => cases e
    | _ => cases rest
  · rintro ⟨j,s,bound,assigned,rfl⟩
    have step := ArrayCallback.bindThis_iff.mpr bound
    have written := Objects.set_iff.mp assigned
    rw [inside,step]
    have update : BoundInvocation.put s j (.string (Assignments.ascii b.key)) (.primitive b.value) =
        some t := by rw [BoundInvocation.put,written]; rfl
    change (do
      let u ← BoundInvocation.put s j (.string (Assignments.ascii b.key)) (.primitive b.value)
      some (Objects.Completion.normal (if b.returnsThis then Objects.Value.object j else .undef),u)) = _
    rw [update]; rfl

def dispatch (strict : Bool) (b : Target) (h : Store) (arg : V) (op : Method) :=
  FunctionDispatch.run (fun _ i => i == callee) (fun _ _ => none) (inside strict b)
    h arg op.request (.object callee)

theorem dispatch_iff {strict : Bool} {b : Target} {h t : Store} {arg v : V} {op : Method} :
    dispatch strict b h arg op = some (.normal v,t) ↔ Returned strict b h arg v t := by
  cases op <;> exact inside_iff (i := callee) (vs := [])

theorem strict_nonobject {b : Target} {h : Store} {arg : V} {op : Method}
    (yes : b.strict true = true) (notRef : ∀ i, arg ≠ .object i) :
    dispatch true b h arg op = none := by
  have no : inside true b h callee arg [] = none := by
    rw [inside,yes,ArrayCallback.strict_this]
    cases arg with
    | object j => exact False.elim (notRef j rfl)
    | _ => rfl
  cases op <;> exact no

end JsProof.Test262.ForwardReceiver
