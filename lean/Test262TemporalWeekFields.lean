import Test262TemporalWeekFieldsRun

/-!
The proof covers every live receiver realm and calendar host that
supports the supplied ids. A constructed initial heap witnesses execution
of the entire array in each mode, including the last length read.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalAccessor (Realm Site Live)
open TemporalCalendarMismatch (Entry Loaded Stored Made readCalendar loaded represented make
  attach canonical)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

structure Base (r : Realm) (ap : ObjectId) (p : Program) (w : World S) : Prop where
  live : Live r p.body.site w
  arrayProto : ∃ o, w.heap.node ap = some o

def Executed (h : Host) (strict : Bool) (r : Realm) (ap : ObjectId) (p : Program)
    (ids : CalendarSlots) (w t : World S) :=
  ∃ a u last, TemporalTypes.Literal (allocation r ap) w (p.names.map text) a u ∧
    TemporalBuiltin.Bound strict "nonIsoCalendars" a ∧
    Runs h strict r ap p.body a (p.names.map text).length u ids 0 p.names t last ∧
    w.extendsHeap t ∧ ∀ i o, w.heap.node i = some o → last i = ids i

def Verified (strict : Bool) (p : Program) :=
  p.names.isEmpty = false ∧ Support CalendarId.all p.names ∧
    ∀ {S} (h : Host) (r : Realm) (ap : ObjectId) (ids : CalendarSlots) (w : World S),
      Support h p.names → Base r ap p w → ∃ t, Executed h strict r ap p ids w t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  unfold check at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1.1,all_calendars ok.2,?_⟩
  intro S host r ap ids w enabled base
  have small : (p.names.map text).length ≤ Arrays.maxLength := by
    rw [List.length_map]
    exact of_decide_eq_true ok.1.2
  obtain ⟨a,u,array,items,wu⟩ := TemporalTypes.literal (allocation r ap) w small
  obtain ⟨t,last,steps,ut⟩ := runs strict ids ap (base.live.later wu) enabled ok.2 items
  exact ⟨t,a,u,last,array,TemporalBuiltin.bound _ _ _,steps,World.append wu ut,
    fun i o node => preserved steps i o (wu.2 _ _ node).1⟩

theorem realized {p : Program} {strict : Bool} (ok : Verified strict p) :
    ∃ r ap ids, ∃ w t : World Unit, Base r ap p w ∧
      Executed CalendarId.all strict r ap p ids w t := by
  let init := TemporalAccessor.Example.world p.body.site
  obtain ⟨_,node,_,ext⟩ := World.push_state init {} none
  have base : Base TemporalAccessor.Example.realm init.heap.nodes.length p (init.push {} none) :=
    ⟨(TemporalAccessor.Example.live _).later ext,⟨_,node⟩⟩
  obtain ⟨t,exec⟩ := ok.2.2 _ _ _ (fun _ => none) _ ok.2.1 base
  exact ⟨_,_,_,_,t,base,exec⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r ap ids, ∃ w t : World Unit, Base r ap p w ∧
      Executed CalendarId.all strict r ap p ids w t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have h := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,h,realized h⟩

end JsProof.Test262.TemporalWeekFields
