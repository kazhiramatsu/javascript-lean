import Test262TemporalZoneTypesPath
import Test262TemporalZoneTypesExample

/-!
Read each entry and destructure its pair before calling the method.
Keep the first exception's post-state for the reverse comparison and
the first table's post-state for the second table.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

def Iteration (strict : Bool) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId)
    (b : Entry) (i : ObjectId) (d : Bool) (c : Cell) (w t : World S) :=
  c.row.label.isSome = true ∧ TemporalCalendar.Readable w c ∧
  ∃ u, Call strict r te fn b i d false c.value w u ∧
    if b = .zoned .compare then Call strict r te fn b i d true c.value u t else u = t

theorem iteration {c : Cell} (strict : Bool) (h : Live r te fn b w) (held : Bound r b i w)
    (ok : TemporalZoneWrong.Prepared d w c ∧ Origin r w c.value ∧ Empty c.value) :
    ∃ t, Iteration strict r te fn b i d c w t ∧ w.extendsHeap t := by
  obtain ⟨⟨label,reads,bad⟩,src,empty⟩ := ok
  obtain ⟨u,first,wu⟩ := call (later := false) strict h held bad src empty (by intro no;cases no)
  by_cases eq : b = .zoned .compare
  · have more : Origin r u c.value := by
      cases e : c.value with
      | object j =>
        rw [e] at src
        rcases src with plain | duration
        · exact Or.inl (wu.2 _ _ plain).1
        · exact Or.inr (wu.2 _ _ duration).1
      | _ => trivial
    obtain ⟨t,second,ut⟩ := call (later := true) strict (h.keep wu) (held.more wu)
      (bad.later wu) more empty (fun _ => eq)
    exact ⟨t,⟨label,reads,u,first,by rw [ite_eq_left eq]; exact second⟩,World.append wu ut⟩
  exact ⟨u,⟨label,reads,u,first,by rw [ite_eq_right eq]⟩,wu⟩

def Loop (strict : Bool) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId)
    (b : Entry) (i : ObjectId) (d : Bool) (rows : List Row) (w t : World S) :=
  ∃ xs a u, TemporalCalendar.Built r w rows xs a u ∧
    TemporalCalendar.Walk true (Iteration strict r te fn b i d) a xs.length u 0 xs t

theorem loop {rows : List Row} (strict : Bool) (h : Live r te fn b w) (held : Bound r b i w)
    (ok : acceptedRows d rows = true) :
    ∃ t, Loop strict r te fn b i d rows w t ∧ w.extendsHeap t := by
  rw [acceptedRows,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨xs,u,run,size,wu,good⟩ := evaluate r w ok.2
  have bound : (xs.map Cell.element).length ≤ Arrays.maxLength := by
    rw [List.length_map,size]; exact ok.1.2
  obtain ⟨a,z,arr,reads,uz⟩ := TemporalTypes.literal r u bound
  rw [List.length_map] at reads
  have wz := World.append wu uz
  have usable : TemporalInfinity.Along (Iteration strict r te fn b i d) xs z := by
    intro c mem y ext
    have wy := World.append wz ext
    exact iteration strict (h.keep wy) (held.more wy) (good c mem y (World.append uz ext))
  obtain ⟨t,steps,zt⟩ := TemporalCalendar.walk true usable reads
  exact ⟨_,⟨xs,a,z,⟨_,run,arr⟩,steps⟩,World.append wz zt⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId)
    (w z : World S) :=
  ∃ i u t, Init strict r p.entry w i u ∧ Loop strict r te fn p.entry i true p.primitive u t ∧
    Loop strict r te fn p.entry i false p.other t z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId) (w : World S),
    Live r te fn p.entry w → ∃ z, Executed strict p r te fn w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r te fn w h
  obtain ⟨i,u,init,held,wu⟩ := initial strict h
  obtain ⟨t,one,ut⟩ := loop strict (h.keep wu) held (Bool.and_eq_true_iff.mp ok).1
  have wt := World.append wu ut
  obtain ⟨z,two,tz⟩ := loop strict (h.keep wt) (held.more ut) (Bool.and_eq_true_iff.mp ok).2
  exact ⟨z,_,_,_,init,one,two,World.append wt tz⟩

end JsProof.Test262.TemporalZoneTypes
