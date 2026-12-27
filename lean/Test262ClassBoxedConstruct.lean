import Test262ClassBoxedRealm

/-!
Primitive conversion is computed before the target prototype lookup.
Only already-numeric operands enter Number. A String operand must be
text or omitted. Object with distinct NewTarget ignores its argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBoxed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

inductive Payload where
  | blank
  | boxed (v : V)

def convert (args : List V) : Brand → Option Payload
  | .ordinary => some .blank
  | .boolean => some (.boxed (flag (ObjectBox.truth (ClassDefault.argument args))))
  | .string =>
    match args with
    | [] => some (.boxed (str ""))
    | .primitive (.text s)::_ => some (.boxed (.primitive (.text s)))
    | _ => none
  | .number =>
    match args with
    | [] => some (.boxed (num 0))
    | .primitive (.number n)::_ => some (.boxed (.primitive (.number n)))
    | _ => none
  | _ => none

def fresh (proto : ObjectId) : Objects.Assign.Boxing State :=
  Assign.freshBox (fun _ => some proto) ObjectBox.remember

def allocate (h : World) (proto : ObjectId) : Payload → Option (ObjectId × World)
  | .blank => some (h.allocate (Boxing.blank proto))
  | .boxed v => do
    let (.normal id,t) ← fresh proto h v | none
    return (id,t)

def Allocated (h : World) (proto id : ObjectId) (t : World) : Payload → Prop
  | .blank => h.allocate (Boxing.blank proto) = (id,t) ∧
    Boxing.Executes ObjectBox.realm h (.derived proto) .undef ⟨.normal id,t,[]⟩
  | .boxed v => fresh proto h v = some (.normal id,t)

def construct (b : Brand) : ClassDefault.Build := fun h args target => do
  let value ← convert args b
  let (.normal (.object proto),t) ← Objects.get plain.calls h target (key "prototype")
    (.object target) h.nodes.length | none
  allocate t proto value

def Constructed (b : Brand) (h : World) (args : List V) (target id : ObjectId) (u : World) :=
  ∃ value proto t, convert args b = some value ∧
    Get plain.calls h target (key "prototype") (.object target) h.nodes.length
      (.normal (.object proto),t) ∧ Allocated t proto id u value

def create (b : Brand) (cls : Layout) (h : World) (x : String) (args : List V) : Option World := do
  let (id,t) ← ClassDefault.defaultBuild cls.ctor b.ctor (construct b) h args cls.ctor
  return put t x (.object id)

def Created (b : Brand) (cls : Layout) (h : World) (x : String) (args : List V) (z : World) :=
  ClassDefault.parent cls.ctor h = (.ok b.ctor,h) ∧
    ∃ id t, Constructed b h args cls.ctor id t ∧ z = put t x (.object id)

variable {h t z : World} {x : String} {target id proto : ObjectId} {args : List V}
  {value : Payload} {v : V} {b : Brand} {cls : Layout}

theorem allocate_iff : allocate h proto value = some (id,t) ↔ Allocated h proto id t value := by
  cases value with
  | blank =>
    constructor
    · intro ok
      have pair := Option.some.inj ok
      cases pair
      exact ⟨rfl,Boxing.run_iff.mp (Boxing.distinct_target _ _ _ _)⟩
    · intro ok;exact congrArg some ok.1
  | boxed v =>
    constructor
    · intro ok
      obtain ⟨⟨c,_⟩,ran,done⟩ := unpack ok
      cases c <;> cases done
      exact ran
    · intro made
      exact repack made rfl

theorem construct_iff :
    construct b h args target = some (id,z) ↔ Constructed b h args target id z := by
  constructor
  · intro ok
    obtain ⟨_,cast,ok⟩ := unpack ok
    obtain ⟨⟨c,_⟩,read,ok⟩ := unpack ok
    cases c with
    | normal proto =>
      cases proto with
      | object _ => exact ⟨_,_,_,cast,get_iff.mpr read,allocate_iff.mp ok⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,_,_,cast,read,allocated⟩
    exact repack cast (repack (get_iff.mp read) (allocate_iff.mpr allocated))

theorem create_iff : create b cls h x args = some z ↔ Created b cls h x args z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack ok
    obtain ⟨base,_,sent,built⟩ := ClassDefault.default_iff.mp made
    cases sent
    cases done
    exact ⟨base,_,_,construct_iff.mp built,rfl⟩
  · rintro ⟨base,_,_,built,rfl⟩
    exact repack (ClassDefault.default_iff.mpr ⟨base,args,rfl,construct_iff.mpr built⟩) rfl

theorem boxed (made : Allocated h proto id t (.boxed v)) :
    h.node id = none ∧ ObjectBox.wrapped t id = some v ∧
    ∃ o, Assign.wrapper (fun _ => some proto) v = some o ∧ t.node id = some o := by
  obtain ⟨_,_,wrapper,same,absent,node,registered,_⟩ := Assign.freshBox_effect
    (show fresh proto h v = some (.normal id,t) from made)
  cases same
  refine ⟨absent,?_,_,wrapper,node⟩
  change t.extra = ObjectBox.remember h.extra id v at registered
  unfold ObjectBox.wrapped
  rw [registered]
  have yes : (id == id) = true := Nat.beq_refl id
  simp only [ObjectBox.remember,List.find?_cons,yes]
  rfl
end JsProof.Test262.ClassBoxed
