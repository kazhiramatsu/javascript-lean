import Test262TypedArrayResizeRead
import Test262TypedArrayResizeLoop

/-! Complete test with three independent resize attempts. Quantify over
all resource schedules and each constructor visited by the helper,
including the optional Float16 constructor. No choice of expected error
feeds the method semantics or the resize rules. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayResize
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayStates

def both (action : Bool → Bool) := action false && action true

theorem both_iff {action : Bool → Bool} : both action = true ↔ ∀ b, action b = true := by
  rw [both,Bool.and_eq_true]
  exact ⟨(fun h b => by cases b;exact h.1;exact h.2),fun h => ⟨h false,h true⟩⟩

def functionTag := Assignments.ascii "function"

structure Headers (p : Program) : Prop where
  method : shared .prototype (.named p.property.name) =
    some (.data (.object p.property.entry.id) true false true)
  advertised : ∀ h, Assignments.ascii (typeName h (.object p.property.entry.id)) = p.typeofMethod
  resize : Constructors.Binds (Properties.standard "ArrayBuffer")
    ["ArrayBuffer","prototype","resize"] resizeEntry
  resizeTag : functionTag = p.typeofResize

def preflight (p : Program) :=
  decide (functionTag = p.typeofMethod ∧ functionTag = p.typeofResize)

def checkKind (p : Program) (k : Element) : Bool :=
  both fun a => both fun b => both fun c => (run p k ⟨a,b,c⟩).isSome

def check (p : Program) : Bool :=
  p.valid && (preflight p && (p.family.elements true).all (checkKind p))

structure Checked (p : Program) (k : Element) : Prop where
  width : own k .constructor (.named "BYTES_PER_ELEMENT") =
    some (.data (number k.bytes) false false false)
  construction : TypedArrayInstances.PrototypeRead k (address .prototype k)
  aligned : (p.setup.layout k).offset % k.bytes = 0
  starts :
    let l := p.setup.layout k
    let cap := Capacity.live (p.setup.extent k).bytes
    validate (l.store cap).slots (l.store cap).load target = .normal (l.record cap)
  all : ∀ r, ∃ h, Executes p k r h

structure Verified (p : Program) : Prop where
  allowed : p.valid = true
  headers : Headers p
  helper : ∀ (features : Features) (float16 : Bool),
    features.direct = [.passthrough] ∧ p.family.elements float16 ≠ [] ∧
    Visits (Checked p) (p.family.elements float16)

variable {p : Program} {k : Element}

theorem preflight_iff : preflight p = true ↔ Headers p := by
  rw [preflight,decide_eq_true_eq]
  constructor
  · rintro ⟨first,last⟩
    refine ⟨(p.property.callable {}).2,fun h => ?_,resize_intrinsic.1,last⟩
    rw [(p.property.callable h).1]
    exact first
  · intro ok
    have typed := ok.advertised {}
    rw [(p.property.callable {}).1] at typed
    exact ⟨typed,ok.resizeTag⟩

private theorem some_value {α : Type} {a : Option α} :
    a.isSome = true ↔ ∃ x, a = some x := by
  cases a with
  | none => exact ⟨(fun bad => by cases bad),(fun ⟨_,bad⟩ => by cases bad)⟩
  | some x => exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩

theorem kind_iff (ok : p.valid = true) : checkKind p k = true ↔ Checked p k := by
  rw [checkKind,both_iff]
  constructor
  · intro every
    obtain ⟨align,_,_,start⟩ := valid_setup (valid_iff.mp ok).1 k
    refine ⟨(widths k).1,TypedArrayInstances.prototype_read _,align,start,?_⟩
    rintro ⟨a,b,c⟩
    have found := both_iff.mp (both_iff.mp (every a) b) c
    obtain ⟨h,eq⟩ := some_value.mp found
    exact ⟨h,(run_iff ok).mp eq⟩
  · intro pass a
    refine both_iff.mpr (fun b => both_iff.mpr (fun c => ?_))
    obtain ⟨h,done⟩ := pass.all ⟨a,b,c⟩
    exact some_value.mpr ⟨h,(run_iff ok).mpr done⟩

theorem verified_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,preflight_iff,Values.checked_all]
  constructor
  · rintro ⟨ok,headers,all⟩
    refine ⟨ok,headers,?_⟩
    intro features enabled
    refine ⟨features.only_passthrough,p.family.nonempty _,visits_iff.mpr ?_⟩
    intro kind mem
    have admitted := ((p.family.admitted kind enabled).mp mem).1
    exact (kind_iff ok).mp (all kind ((p.family.admitted kind true).mpr ⟨admitted,.inl rfl⟩))
  · intro verified
    refine ⟨verified.allowed,verified.headers,?_⟩
    intro kind member
    have visits := (verified.helper ⟨false,false,false⟩ true).2.2
    exact (kind_iff verified.allowed).mpr (visits_iff.mp visits kind member)

theorem Verified.each (ok : Verified p) (inFamily : p.family.contains k = true)
    (r : Schedule) : ∃ h, Executes p k r h ∧ ∀ t, Executes p k r t → t = h := by
  have mem := (p.family.admitted k true).mpr ⟨inFamily,.inl rfl⟩
  have visits := (ok.helper ⟨false,false,false⟩ true).2.2
  obtain ⟨h,done⟩ := (visits_iff.mp visits k mem).all r
  exact ⟨h,done,fun _ other => Executes.unique ok.allowed other done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified_iff.mp ok⟩

end JsProof.Test262.TypedArrayResize
