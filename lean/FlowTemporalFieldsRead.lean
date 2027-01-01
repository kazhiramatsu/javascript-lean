import FlowTemporalFieldsConvert

/-!
Get each field from the actual bag and check the corresponding conversion.
A range failure ends the plan before the next Get, even when the suffix
would be unavailable or invalid.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFields
open Objects Objects.Temporal TemporalWorld
open TemporalTypes (Part Bag Access Stage Result Atom Seen convert converted)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t : World S} {i : ObjectId}
  {xs : Bag} {ks more : List Part} {k : Part} {a : Option Atom} {stage : Stage}

def scalar (k : Part) (a : Option Atom) : Code S Stage :=
  match conversion k a with
  | none => .blocked "unsupported Temporal field conversion"
  | some x => .done x

theorem scalar_iff : Runs sys (scalar k a) w stage t ↔
    TemporalTypes.Result k a stage ∧ w = t := by
  rw [scalar,← conversion_iff]
  cases conversion k a with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
  | some x => rw [Runs.done_iff,Option.some.injEq]

def field (i : ObjectId) (k : Part) (a : Option Atom) : Code S Stage :=
  seq (checkAt 2 i k.key (TemporalTypes.readValue a)) (scalar k a)

theorem field_iff : Runs sys (field i k a) w stage t ↔
    Seen w i k a ∧ TemporalTypes.Result k a stage ∧ w = t := by
  rw [field,seq_iff]
  constructor
  · rintro ⟨_,get,converted⟩
    obtain ⟨seen,rfl⟩ := checkAt_iff.mp get
    exact ⟨seen,scalar_iff.mp converted⟩
  · exact fun ⟨seen,step,eq⟩ =>
      ⟨_,checkAt_iff.mpr ⟨seen,rfl⟩,scalar_iff.mpr ⟨step,eq⟩⟩

def inspect (i : ObjectId) (xs : Bag) : List Part → Code S Stage
  | [] => .done .proceed
  | k :: ks =>
    (field i k (TemporalTypes.lookup k xs)).bind fun
      | .range => .done .range
      | .proceed => inspect i xs ks

theorem inspect_iff : Runs sys (inspect i xs ks) w stage t ↔
    Access w i xs ks stage ∧ w = t := by
  induction ks with
  | nil =>
    rw [inspect,Runs.done_iff]
    constructor
    · rintro ⟨rfl,eq⟩; exact ⟨.done,eq⟩
    · rintro ⟨h,eq⟩; cases h; exact ⟨rfl,eq⟩
  | cons k ks ih =>
    rw [inspect,Runs.bind_iff]
    constructor
    · rintro ⟨label,_,first,tail⟩
      obtain ⟨seen,stage,rfl⟩ := field_iff.mp first
      cases label with
      | range => cases tail; exact ⟨.stop seen stage,rfl⟩
      | proceed =>
        obtain ⟨rest,eq⟩ := ih.mp tail
        exact ⟨.more seen stage rest,eq⟩
    · rintro ⟨read,rfl⟩
      cases read with
      | more seen good rest =>
        exact ⟨.proceed,_,field_iff.mpr ⟨seen,good,rfl⟩,ih.mpr ⟨rest,rfl⟩⟩
      | stop seen bad => exact ⟨.range,_,field_iff.mpr ⟨seen,bad,rfl⟩,.done⟩

theorem trace_access : Trace (inspect i xs ks) w stage t ↔
    Access w i xs ks stage ∧ w = t := trace_iff.trans inspect_iff

theorem append :
    Trace (inspect i xs (ks ++ more)) w stage t ↔
      (Trace (inspect i xs ks) w .range w ∧ stage = .range ∧ w = t) ∨
      (Trace (inspect i xs ks) w .proceed w ∧ Trace (inspect i xs more) w stage t) := by
  rw [trace_access,trace_access,trace_access,trace_access]
  induction ks with
  | nil =>
    rw [List.nil_append]
    exact ⟨fun yes => .inr ⟨⟨.done,rfl⟩,yes⟩,fun
      | .inl ⟨⟨bad,_⟩,_⟩ => by cases bad
      | .inr ⟨_,yes⟩ => yes⟩
  | cons k ks ih =>
    rw [List.cons_append]
    constructor
    · rintro ⟨run,eq⟩
      cases run with
      | stop seen bad => exact .inl ⟨⟨.stop seen bad,rfl⟩,rfl,eq⟩
      | more seen good rest =>
        rcases ih.mp ⟨rest,eq⟩ with ⟨⟨bad,_⟩,out⟩|⟨⟨left,_⟩,right⟩
        · exact .inl ⟨⟨.more seen good bad,rfl⟩,out⟩
        · exact .inr ⟨⟨.more seen good left,rfl⟩,right⟩
    · rintro (⟨⟨bad,_⟩,rfl,eq⟩|⟨⟨left,_⟩,right⟩)
      · cases bad with
        | stop seen bad => exact ⟨.stop seen bad,eq⟩
        | more seen good rest =>
          exact ⟨.more seen good (ih.mpr (.inl ⟨⟨rest,rfl⟩,rfl,eq⟩)).1,eq⟩
      · cases left with
        | more seen good rest =>
          exact ⟨.more seen good (ih.mpr (.inr ⟨⟨rest,rfl⟩,right⟩)).1,right.2⟩

end JsProof.Test262.TemporalFields
