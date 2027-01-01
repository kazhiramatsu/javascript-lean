import FlowPropertiesFile
import Test262TemporalProperty

/-!
The optional assertion preceding verifyProperty. Read the current own data
property on the supplied heap. As in the intrinsic table, an object-valued
method slot denotes the designated callable. The holder, function identity,
caller state and all other properties remain parameters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPropertyComposition
open Values Objects Properties
open TemporalMetadata (Observed)
open PropertyComposition (Invocation Code seq seq_iff expect_step)
open Flow.ObjectEffect (require lift normal inspect)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {o : Object} {i fn : ObjectId}
  {r : Option TemporalMetadata.Read} {site : Site} {s : Statement}
  {table : Table} {tables : Statement → Table} {p : TemporalMetadata.Program}

def present (typeOf : Bool) : Objects.Value → Option Datum
  | .object _ => if typeOf then some (.text ((bytes "function").map Char.toNat)) else none
  | .primitive v => if typeOf then none else some v
  | .symbol _ => none

theorem present_original (site : Site) (typeOf : Bool) (fn : ObjectId) :
    present typeOf (site.original fn) = TemporalMetadata.result site typeOf fn := by
  cases typeOf <;> cases site with
  | mk entry field => cases field <;> rfl

def compare (r : TemporalMetadata.Read) (v : Objects.Value) : Bool :=
  (present r.typeOf v).any fun d => Harness.accepts (some true) d r.expected.datum

theorem compare_iff {r : TemporalMetadata.Read} :
    compare r (site.original fn) = true ↔
      ∀ id, ∃ value, TemporalMetadata.result site r.typeOf id = some value ∧
        Harness.Returns (some true) value r.expected.datum := by
  rw [compare,present_original]
  constructor
  · intro hit id
    cases val : TemporalMetadata.result site r.typeOf fn with
    | none => rw [val] at hit; cases hit
    | some v =>
      rw [val] at hit
      refine ⟨v,?_,(Harness.accepts_iff _ _ _).mp hit⟩
      exact (TemporalMetadata.independent site r.typeOf id).trans
        ((TemporalMetadata.independent site r.typeOf fn).symm.trans val)
  · intro valid
    obtain ⟨v,val,proof⟩ := valid fn
    rw [val]
    exact (Harness.accepts_iff _ _ _).mpr proof

theorem before_iff : TemporalMetadata.before s site r = true ↔ Observed s site r := by
  cases r with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some r =>
    rw [TemporalMetadata.before,Bool.and_eq_true,decide_eq_true_eq]
    unfold Observed
    dsimp only
    refine and_congr_right fun _ => ?_
    rw [← present_original]
    exact compare_iff

def read (call : Calls S) (s : Statement) (i : ObjectId) :
    Option TemporalMetadata.Read → Code S
  | none => .done ()
  | some r =>
    seq (require (decide (r.path = s.target ++ [s.property])))
      (normal (lift (fun h => get call h i s.key (.object i) 1))
        fun value => require (compare r value))

theorem read_iff (node : h.node i = some o)
    (own : o.own s.key = some (site.descriptor fn)) :
    Runs sys (read call s i r) h () t ↔ Observed s site r ∧ h = t := by
  cases r with
  | none =>
    rw [read,Runs.done_iff]
    exact ⟨fun hit => ⟨trivial,hit.2⟩,fun hit => ⟨rfl,hit.2⟩⟩
  | some r =>
    rw [read,expect_step,decide_eq_true_eq,Flow.ObjectEffect.normal_iff]
    constructor
    · rintro ⟨path,_,_,got,seen⟩
      obtain ⟨eq,rfl⟩ := Flow.ObjectEffect.require_iff.mp seen
      obtain ⟨rfl,rfl⟩ := PropertyComposition.ordinary_read node own
        (get_iff.mpr (Runs.action_iff.mp got))
      exact ⟨⟨path,compare_iff.mp eq⟩,rfl⟩
    · rintro ⟨⟨path,valid⟩,rfl⟩
      have got : Get call h i s.key (.object i) 1 (.normal (site.original fn),h) :=
        ⟨_,.own node own,.data⟩
      exact ⟨path,_,_,Runs.action_iff.mpr (get_iff.mp got),
        Flow.ObjectEffect.require_iff.mpr ⟨compare_iff.mpr valid,rfl⟩⟩

end JsProof.Test262.TemporalPropertyComposition
