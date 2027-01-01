import JSiteDataExact

/-!
A local ES5 condition, separate from the existing heap invariant. Its
decidable part inspects descriptor contents before evaluation. The
common Datum domain also has BigInt, which is well formed there. This
comparison is limited to the value domains.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

/-- ES5 data are proper Values. An accessor's targets must be live and callable. -/
def ES5Descriptor (s : T) : Objects.Descriptor → Prop
  | .data v _ _ _ => Value s (.val v)
  | .accessor g w _ _ => LiveAccessor s g ∧ LiveAccessor s w

/-- Contents of one live receiver's own property table. This does not constrain
    property names, prototype ancestors, or values returned by invoking getters. -/
structure ES5Own (s l : T) : Prop where
  live : IsObj (getObj s l)
  read : ∀ {o : Objects.Object} {c m}, getObj s l = record o c m →
    ∀ {key d}, o.own key = some d → ES5Descriptor s d

def ES5Tables (s : T) : Prop := ∀ l, Bound (s.atN 0) l → ES5Own s l

def primitiveOK : Datum → Bool
  | .big _ => false
  | d => d.wellFormed

def payloadOK : Objects.Descriptor → Bool
  | .data (.primitive d) _ _ _ => primitiveOK d
  | .data (.symbol _) _ _ _ => false
  | _ => true

def propertiesOK (o : Objects.Object) : Bool := o.properties.all fun p => payloadOK p.2

variable {s t l c m : T} {v : Objects.Value} {d : Objects.Descriptor} {o : Objects.Object}

theorem primitiveOK_current (d : Datum) :
    primitiveOK d = true ↔ d.WellFormed ∧ ∀ z : Int, d ≠ .big z := by
  cases d with
  | big z => simp [primitiveOK]
  | _ => simp [primitiveOK,Datum.wellFormed_iff]

theorem primitiveOK_iff (d : Datum) : primitiveOK d = true ↔ Primitive (.val (.primitive d)) := by
  cases d with
  | undef => exact ⟨fun _ => .undef,fun _ => rfl⟩
  | null => exact ⟨fun _ => .null,fun _ => rfl⟩
  | flag b => exact ⟨fun _ => .boolean b,fun _ => rfl⟩
  | number n => exact ⟨fun _ => .number n,fun _ => rfl⟩
  | text u =>
    change (Datum.text u).wellFormed = true ↔ _
    rw [Datum.wellFormed_iff]
    exact ⟨fun h => .string u h,fun h => by cases h with | string _ ok => exact ok⟩
  | big _ => exact ⟨(fun h => by cases h),fun h => by cases h⟩

theorem ES5Descriptor.live (h : ES5Descriptor s d) : LiveDescriptor s d := by
  cases d with
  | data v _ _ _ =>
    change Value s (.val v) at h
    exact h.linked
  | accessor _ _ _ _ => exact h

theorem ES5Descriptor.later (h : ES5Descriptor s d) (next : Later s t) : ES5Descriptor t d := by
  cases d with
  | data v _ _ _ =>
    change Value s (.val v) at h
    exact h.later next
  | accessor _ _ _ _ => exact next.descriptor h.live

theorem ES5Descriptor_iff : ES5Descriptor s d ↔ LiveDescriptor s d ∧ payloadOK d = true := by
  cases d with
  | accessor _ _ _ _ => exact ⟨fun h => ⟨h,rfl⟩,And.left⟩
  | data v w e f =>
    change Value s (.val v) ↔ LiveValue s v ∧ payloadOK (.data v w e f) = true
    cases v with
    | primitive p =>
      change _ ↔ True ∧ primitiveOK p = true
      rw [true_and,primitiveOK_iff]
      exact ⟨fun h => by cases h with | primitive h => exact h,Value.primitive⟩
    | object i => exact ⟨fun h => ⟨h.location,rfl⟩,fun h => .object h.1⟩
    | symbol _ =>
      constructor
      · intro h
        cases h with | primitive p => cases p
      · exact fun h => False.elim h.1

theorem owned_member {k : Objects.Key} (hit : o.own k = some d) :
    (k,d) ∈ o.properties := by
  rcases o with ⟨p,e,xs⟩
  induction xs with
  | nil => cases hit
  | cons a xs ih =>
    rcases a with ⟨key,x⟩
    change (if k = key then some x else (Objects.Object.mk p e xs).own k) = some d at hit
    split at hit
    · rename_i same
      subst k
      cases hit
      exact .head _
    · exact .tail _ (ih hit)

theorem StateOK.es5_iff (hs : StateOK s) (read : getObj s l = record o c m) :
    ES5Own s l ↔ propertiesOK o = true := by
  rw [propertiesOK,List.all_eq_true]
  have h := hs.record_body read
  constructor
  · intro ok p mem
    rcases p with ⟨k,desc⟩
    have found := own_of_member h.unique mem
    exact (ES5Descriptor_iff.mp (ok.read read found)).2
  · intro all
    refine ⟨(hs.domain _).mpr (bound_record read),?_⟩
    intro a x y seen k desc hit
    have eq := T.obj.inj (congrArg (fun z : T => z.atN 0) (seen.symm.trans read))
    subst a
    exact ES5Descriptor_iff.mpr ⟨h.own k desc hit,all (k,desc) (owned_member hit)⟩

end JsProof.JSCert.Typed.Invariant
