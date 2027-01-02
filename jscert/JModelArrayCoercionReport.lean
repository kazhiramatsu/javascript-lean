import JModelArrayCoercionCall

/-!
Agreement is a second method invocation, using the exact heap returned
by the first, even when it allocates. A TypeError assertion constructs
and inspects the exception. A caught Test262 sentinel must already exist
with a distinct prototype in the post-call heap.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayConversionVM
open Objects Test262
open Test262.GeneratorMeta (V)
open Test262.ArrayCoercion (Memory Reply Expect Observed typeError typeProto harnessProto chars identify)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open Flow.ObjectEffect (inspect inspect_iff)
variable {h t : Memory} {i j p : ObjectId} {test : Bool} {x : Expect}
  {ans : Objects.Completion V} {out : Reply}

def hasParent (i p : Nat) : Code Memory Unit :=
  inspect fun h => (h.node i).any fun o => decide (o.prototype = some p)

theorem parent_iff : Runs machine (hasParent i p) h () t ↔
    h = t ∧ ∃ o, h.node i = some o ∧ o.prototype = some p := by
  rw [hasParent,inspect_iff]
  refine ⟨fun r => ⟨r.2,ArrayCoercion.identified r.1⟩,?_⟩
  rintro ⟨rfl,o,found,expected⟩
  rw [found]
  exact ⟨decide_eq_true expected,rfl⟩

def instanceOf (j : Nat) (test : Bool) : Code Memory Unit :=
  if test then (Flow.PrototypeGraph.contains j typeProto).bind fun b => require (b = true) (.done ())
  else .done ()

theorem instance_iff : Runs machine (instanceOf j test) h () t ↔
    h = t ∧ (test = true → Lineage.contains h j typeProto = some true) := by
  cases test with
  | false =>
    exact ⟨fun ok => ⟨(Flow.Runs.done_iff.mp ok).2,fun bad => by cases bad⟩,
      fun ⟨eq,_⟩ => Flow.Runs.done_iff.mpr ⟨rfl,eq⟩⟩
  | true =>
    rw [instanceOf,ite_eq_left rfl,Flow.Linear.joined]
    constructor
    · rintro ⟨b,u,got,good⟩
      obtain ⟨rfl,done⟩ := require_iff.mp good
      cases done
      rw [Flow.PrototypeGraph.contains_effect] at got
      obtain ⟨_,path,eq⟩ := Assign.map_some got
      cases eq
      exact ⟨rfl,fun _ => path⟩
    · rintro ⟨rfl,path⟩
      refine ⟨true,h,?_,require_iff.mpr ⟨rfl,.done⟩⟩
      rw [Flow.PrototypeGraph.contains_effect,path rfl]
      rfl

def fault (test : Bool) : Code Memory Unit :=
  (alloc {prototype:=some typeProto}).bind fun j =>
  (hasParent j typeProto).bind fun _ => instanceOf j test

theorem fault_iff : Runs machine (fault test) h () t ↔
    ∃ j o, typeError h = (j,t) ∧ t.node j = some o ∧ o.prototype = some typeProto ∧
      (test = true → Lineage.contains t j typeProto = some true) := by
  rw [fault,Flow.Linear.joined]
  constructor
  · rintro ⟨j,u,alloced,others⟩
    obtain ⟨⟨⟩,v,parent,lineage⟩ := Flow.Runs.bind_iff.mp others
    obtain ⟨rfl,o,node,kind⟩ := parent_iff.mp parent
    obtain ⟨rfl,chain⟩ := instance_iff.mp lineage
    exact ⟨j,o,Option.some.inj alloced,node,kind,chain⟩
  · rintro ⟨j,o,made,node,kind,chain⟩
    exact ⟨j,t,congrArg some made,Flow.Runs.bind_iff.mpr
      ⟨(),t,parent_iff.mpr ⟨rfl,o,node,kind⟩,instance_iff.mpr ⟨rfl,chain⟩⟩⟩

def observe (i : ObjectId) : Expect → Objects.Completion V → Code Memory Unit
  | .normal d _,r => require (r = .normal (.primitive d)) (.done ())
  | .raised s,r => require (r = .throwValue (chars s)) (.done ())
  | .agrees,.normal (.primitive (.text s)) =>
    (call i (.join .undef)).bind fun v => require (v = .normal (chars s)) (.done ())
  | .typeError test,.typeError => fault test
  | .sentinel,.throwValue (.object j) => hasParent j harnessProto
  | _,_ => .blocked "unexpected array conversion completion"

theorem observe_iff : Runs machine (observe i x ans) h () t ↔ Observed i x (ans,h) t := by
  constructor
  · intro run
    cases x with
    | normal =>
      obtain ⟨rfl,done⟩ := require_iff.mp run
      cases done; exact .normal
    | raised =>
      obtain ⟨rfl,done⟩ := require_iff.mp run
      cases done; exact .thrown
    | agrees =>
      cases ans with
      | normal v =>
        cases v with
        | primitive d =>
          cases d with
          | text =>
            obtain ⟨_,_,again,matched⟩ := Flow.Runs.bind_iff.mp run
            obtain ⟨rfl,done⟩ := require_iff.mp matched
            cases done
            exact .agrees (called_iff.mp (Flow.VM.execution_iff.mpr again))
          | _ => cases run
        | _ => cases run
      | _ => cases run
    | typeError =>
      cases ans with
      | typeError =>
        obtain ⟨_,_,made,node,kind,chain⟩ := fault_iff.mp run
        exact .typeError made node kind chain
      | _ => cases run
    | sentinel =>
      cases ans with
      | throwValue v =>
        cases v with
        | object =>
          obtain ⟨rfl,_,node,kind⟩ := parent_iff.mp run
          exact .sentinel node kind
        | _ => cases run
      | _ => cases run
  · intro old
    cases old with
    | normal | thrown => exact require_iff.mpr ⟨rfl,.done⟩
    | agrees again =>
      exact Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp (called_iff.mpr again),
        require_iff.mpr ⟨rfl,.done⟩⟩
    | typeError made node kind chain => exact fault_iff.mpr ⟨_,_,made,node,kind,chain⟩
    | sentinel node kind => exact parent_iff.mpr ⟨rfl,_,node,kind⟩

theorem identified {o : Object} (node : h.node i = some o)
    (kind : o.prototype = some p) : identify h i p = true := by
  rw [identify,node]
  exact decide_eq_true kind

theorem guarded {b : Bool} (ok : b = true) : (guard b : Option Unit) = some () := by
  cases ok
  rfl

theorem conclude_iff : ArrayCoercion.conclude i x out = some t ↔ Observed i x out t := by
  refine ⟨ArrayCoercion.observed,?_⟩
  intro seen
  cases seen with
  | normal | thrown =>
    rw [ArrayCoercion.conclude,decide_eq_true (Eq.refl _)]
    rfl
  | agrees again =>
    rename_i before s
    unfold ArrayCoercion.conclude
    dsimp only [chars]
    rw [call_iff.mpr (called_iff.mpr again)]
    change (guard (decide (chars s = chars s)) >>= fun _ => some t) = some t
    rw [guarded (decide_eq_true (Eq.refl (chars s)))]
    rfl
  | @typeError _ j _ _ test made node kind chain =>
    rw [ArrayCoercion.conclude,made]
    dsimp only
    have valid : (!test || decide (Lineage.contains t j typeProto = some true)) = true := by
      cases test with
      | false => rfl
      | true => exact decide_eq_true (chain rfl)
    rw [guarded (identified node kind),guarded valid]
    rfl
  | sentinel node kind =>
    rw [ArrayCoercion.conclude,guarded (identified node kind)]
    rfl

end JsProof.JSCert.Registered.ArrayConversionVM
