import JModelIteratorTrapRead
import JModelIteratorClassFieldPrepare

/-!
Allocate the log, handler graph and the two distinct proxy layers. The declaration and instance allocation protocols are shared with iterator class tests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrapVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph getKey bad route link label)
open IteratorInputs (context hooks)
open IteratorShape (ordinaryFunction)
open IteratorProxy (Trap Models)
variable {c : Observer} {g : Graph} {m : Method} {d : Values.Datum}
  {p : IteratorTrap.Program} {fixed : Bool} {call : Calls Cell}
open FromClient (allocate)
open IteratorClassFields (Boundary declare create)

def observe : Code Memory Observer :=
  (allocate (Arrays.build (some IteratorTrace.arrayProto) 0 [])).bind fun log =>
    (allocate {prototype := some root}).bind fun dummy =>
      (allocate ordinaryFunction).bind fun factory =>
        (allocate {prototype := some root,properties := [(getKey,.fresh (.object factory))]}).bind
          fun handler => (allocate {}).bind fun proxy =>
            .done ⟨log,dummy,factory,handler,proxy⟩

theorem observe_iff : Ends observe h c t ↔ IteratorTrap.observe h = (c,t) := by
  rw [relation,Flow.Linear.runs_iff]
  exact ⟨fun ok => Option.some.inj ok,fun ok => congrArg some ok⟩

def wrap (c : Observer) (i : ObjectId) : Code Memory Graph :=
  (allocate {}).bind fun id => .done ⟨c,i,id⟩

theorem wrap_iff : Ends (wrap c i) h g t ↔ IteratorTrap.wrap c h i = (g,t) := by
  rw [relation,Flow.Linear.runs_iff]
  exact ⟨fun ok => Option.some.inj ok,fun ok => congrArg some ok⟩

theorem fresh (ran : Ends (wrap c i) h g t) :
    h.node g.proxy = none ∧ t.node g.proxy = some {} ∧
    (∀ j o, h.node j = some o → t.node j = some o) ∧
    route g t g.proxy = .live i c.outer :=
  IteratorTrap.target_fresh (wrap_iff.mp ran)

def Instance (fixed : Bool) (cls : ObjectId) (h : Memory) (i : ObjectId) (t : Memory) :=
  if fixed then Ends (create cls none) h i t else Boundary h cls none i t

def Setup (fixed : Bool) (g : Graph) (h : Memory) :=
  ∃ c t cls u i z, Ends observe IteratorInputs.start c t ∧
    Ends (declare none) t cls u ∧ Instance fixed cls u i z ∧ Ends (wrap c i) z g h

theorem prepared : Setup false g h ↔ IteratorTrap.Prepared g h :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr observe_iff
      (and_congr IteratorClassFields.declared
        (and_congr IteratorClassFields.boundary_iff wrap_iff))

theorem weaker (made : Setup true g h) : Setup false g h := by
  obtain ⟨c,t,cls,u,i,z,observe,clsDef,build,last⟩ := made
  exact ⟨c,t,cls,u,i,z,observe,clsDef,IteratorClassFields.preserve build,last⟩

theorem instance_iff : Instance true j h i t ↔ IteratorLazy.create h j none = some (i,t) := by
  change Ends (create j none) h i t ↔ _
  rw [relation,Flow.Linear.runs_iff,IteratorClassFields.create_eq]

theorem declaration :
    Ends (declare none) h i t ↔ IteratorLazy.declare h none = some (i,t) := by
  rw [relation,Flow.Linear.runs_iff,IteratorClassFields.declare_eq]

theorem setup_iff : Setup true g h ↔ IteratorTrap.setup = some (g,h) := by
  constructor
  · rintro ⟨c,t,j,u,i,z,first,decl,made,last⟩
    rw [IteratorTrap.setup,observe_iff.mp first]
    dsimp only
    rw [declaration.mp decl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [instance_iff.mp made]
    exact congrArg some (wrap_iff.mp last)
  · intro ok
    unfold IteratorTrap.setup at ok
    cases first : IteratorTrap.observe IteratorInputs.start with
    | mk c t =>
      rw [first] at ok
      obtain ⟨⟨j,u⟩,decl,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨i,z⟩,made,eq⟩ := Assign.bind_some_iff.mp rest
      exact ⟨c,t,j,u,i,z,observe_iff.mpr first,declaration.mpr decl,
        instance_iff.mpr made,wrap_iff.mpr (Option.some.inj eq)⟩

end JsProof.JSCert.Registered.IteratorTrapVM
