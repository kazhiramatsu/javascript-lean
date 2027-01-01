import FlowSuperReference
import FlowEffects

/-! Read from the captured base, call with the original receiver and
write into the receiver's own slot. The base search may traverse
several prototype links and its result need not be an own property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Super
open Objects (Object Descriptor Search)
open Objects.Prototypes (encode)

variable {sys : Machine} {s u t w : World} {m : Module} {out : Reply}
  {i j home id : Nat} {receiver raw base v x : Val} {k : Key} {d : Descriptor}
  {e c : Bool} {o : Object} {index expr : Expr} {g setter : Nat}

theorem read_iff (conversion : propertyKey raw = some k) :
    Runs sys (Act.read m (.inherited (.object i) raw receiver)) s out t ↔
      Runs sys (Act.superReadAt m receiver i k) s out t := by
  rw [Act.read,Act.member,conversion]

theorem write_iff (conversion : propertyKey raw = some k) :
    Runs sys (Act.write m (.inherited (.object i) raw receiver) v) s out t ↔
      Runs sys (Act.superWriteAt m receiver v i k) s out t := by
  rw [Act.write,Act.member,conversion]

theorem found_iff (ordinary : Module.callableIn m s.heap i = none)
    (regular : Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length (some ⟨j,d⟩)) :
    Runs sys (Act.superReadAt m receiver i k) s out t ↔
      Runs sys (Act.readDescriptor receiver d) s out t := by
  rw [Act.superReadAt,Runs.read_iff,regular,ordinary,path.run]
  rfl

theorem getter_iff {set : Option Nat}
    (ordinary : Module.callableIn m s.heap i = none)
    (regular : Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length (some ⟨j,.accessor (some g) set e c⟩)) :
    Runs sys (Act.superReadAt m receiver i k) s out t ↔
      Runs sys (.send (.invoke g receiver [])) s out t :=
  found_iff ordinary regular path

theorem setter_iff {get : Option Nat}
    (ordinary : Module.callableIn m s.heap i = none)
    (regular : Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length (some ⟨j,.accessor get (some setter) e c⟩)) :
    Runs sys (Act.superWriteAt m receiver v i k) s out t ↔
      ∃ r, Runs sys (.send (.invoke setter receiver [v])) s r t ∧
        r.map (fun _ => v) = out := by
  rw [Act.superWriteAt,Runs.read_iff,regular,ordinary,path.run]
  change Runs sys (Act.bind (.send (.invoke setter receiver [v])) _) _ _ _ ↔ _
  rw [Act.bind,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,ran,tail⟩
    cases r <;> obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp tail <;> exact ⟨_,ran,rfl⟩
  · rintro ⟨r,ran,rfl⟩
    cases r <;> exact ⟨_,_,ran,.done⟩

theorem data_iff (ordinary : Module.callableIn m s.heap i = none)
    (regular : Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length (some ⟨j,.data x true e c⟩)) :
    Runs sys (Act.superWriteAt m receiver v i k) s out t ↔
      Runs sys (Act.writeReceiver m s k v receiver) s out t := by
  rw [Act.superWriteAt,Runs.read_iff,regular,ordinary,path.run]
  rfl

theorem readonly (ordinary : Module.callableIn m s.heap i = none)
    (regular : Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length (some ⟨j,.data x false e c⟩)) :
    Runs sys (Act.superWriteAt m receiver v i k) s (.error .typeError) s := by
  rw [Act.superWriteAt,Runs.read_iff,regular,ordinary,path.run]
  exact .done

theorem replace (hit : Own m s.heap id o k (.data x true e c)) :
    Runs sys (Act.writeReceiver m s k v (.object id)) s (.ok v)
      {s with heap := updateOwn s.heap id o k (.data v true e c)} := by
  have data := Objects.writeData_iff.mp
    (Objects.WriteData.replace (v := v) hit.node hit.field)
  rw [Act.writeReceiver,hit.regular,hit.ordinary,hit.node]
  dsimp only
  rw [hit.field,hit.plain,data]
  exact .write .done

theorem receiver_accessor {get set : Option Nat}
    (hit : Own m s.heap id o k (.accessor get set e c)) :
    Runs sys (Act.writeReceiver m s k v (.object id)) s (.error .typeError) s := by
  rw [Act.writeReceiver,hit.regular,hit.ordinary,hit.node]
  dsimp only
  rw [hit.field]
  exact .done

theorem read (ref : Runs sys (evaluate m index) s (.ok (.ref (.inherited base raw receiver))) u)
    (access : Runs sys (Act.read m (.inherited base raw receiver)) u out t) :
    Runs sys (eval m index) s out t :=
  ref.thenDo (k := Operand.get m) access

theorem assign (ref : Runs sys (evaluate m index) s (.ok (.ref (.inherited base raw receiver))) u)
    (rhs : Runs sys (eval m expr) u (.ok v) w)
    (set : Runs sys (Act.write m (.inherited base raw receiver) v) w out t) :
    Runs sys (eval m (.assign index expr)) s out t := by
  apply Runs.evalOperand (k := fun target => assignment m target (eval m expr)) _ ref
  · exact rhs.thenDo (k := Act.write m _) set
  · rw [evaluate]; rfl

theorem call {args : List Expr} {values : List Val}
    (ref : Runs sys (evaluate m index) s (.ok (.ref (.inherited base raw receiver))) u)
    (access : Runs sys (Act.read m (.inherited base raw receiver)) u (.ok v) w)
    {z : World} (evaluated : Runs sys (arguments m args) w (.ok values) z)
    (run : Runs sys (Act.invoke v receiver values) z out t) :
    Runs sys (eval m (.call index args)) s out t := by
  refine Runs.evalOperand (k := fun target => callTarget m target (arguments m args))
    (by rw [evaluate]) ref ?_
  unfold callTarget
  apply access.thenDo
  exact evaluated.thenDo run

theorem null_assignment {self : Val} (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self))
    (key : Runs sys (eval m index) s (.ok raw) u)
    (node : u.heap.node home = some o) (root : o.prototype = none)
    (rhs : Runs sys (eval m expr) u (.ok v) t) :
    Runs sys (eval m (.assign (.superGet index) expr)) s (.error .typeError) t := by
  apply assign (reference bound ready key node) rhs
  rw [root]
  exact .done

end JsProof.Flow.Super
